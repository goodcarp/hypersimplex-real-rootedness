//! The byte inventory (the copy's L.14 item 1).
//!
//! The author's join compares the bytes of its inputs with a manifest written
//! together with them and types no digest (L.14, "Authentication. No digest is typed in the program").
//! Here every digest is PINNED, so a changed input is refused even if a manifest is updated.
//! The pins are read from the crate's file `data/pinned.sha256` (one line per file:
//! 64 lowercase hexadecimal digits, two blanks, the file name), which is built into the
//! program when it is compiled:
//!
//! * the 28 transcripts: the copy prints no digest for them, so the pins are the digests of
//!   the files as read on 2026-12-11.  They equal those of the Arb programs'
//!   manifest `arb/work/data6/inputs6.sha256`, 28 of 28;
//! * the 4 CSV files: the first sign table, `data/machine/`, whose digests must also be
//!   the ones listed in `data/machine/SHA256SUMS`.
//!
//! Every digest is computed by this crate's own SHA-256 (`sha256.rs`).

use crate::exact::{need, refuse, R};
use crate::sha256::sha256_hex;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

/// The file of pinned digests, relative to the crate folder, and its text.
pub const PINS_FILE: &str = "data/pinned.sha256";
pub const PINS_TEXT: &str = include_str!("../data/pinned.sha256");

/// The 28 transcripts the join parses, with the names of Table L.1.1 (note `count-low-6.txt`,
/// not `-5`), grouped as in L.14 item 1: (tag, file).
pub const TRANSCRIPTS: [(&str, &str); 28] = [
    ("count-low", "count-low-6.txt"),
    ("count-high", "count-high-5.txt"),
    ("count-five", "count-five-5.txt"),
    ("count-four", "count-four-5.txt"),
    ("count-extension", "count-extension-5.txt"),
    ("count-infinite", "count-infinite-5.txt"),
    ("endpoint", "endpoint-5.txt"),
    ("zone-radial", "zone-radial-5.txt"),
    ("density", "density-5.txt"),
    ("density-tail", "density-tail-5.txt"),
    ("sparse", "sparse-5.txt"),
    ("prism-low", "prism-low-5.txt"),
    ("prism-mid", "prism-mid-5.txt"),
    ("prism-six", "prism-six-5.txt"),
    ("prism-sixhalf", "prism-sixhalf-5.txt"),
    ("prism-seven", "prism-seven-5.txt"),
    ("prism-sevenhalf", "prism-sevenhalf-5.txt"),
    ("prism-eight", "prism-eight-5.txt"),
    ("prism-nine", "prism-nine-5.txt"),
    ("prism-ten", "prism-ten-5.txt"),
    ("prism-forward", "prism-forward-5.txt"),
    ("zone-six", "zone-six-5.txt"),
    ("zone-seven", "zone-seven-5.txt"),
    ("zone-nine", "zone-nine-5.txt"),
    ("zone-high", "zone-high-5.txt"),
    ("low-3-23", "low-3-23-6.txt"),
    ("low-24-45", "low-24-45-6.txt"),
    ("low-46-64", "low-46-64-6.txt"),
];

/// The four files of the first sign table (data/machine/).
pub const CSV_NAMES: [&str; 4] = [
    "ranks_2_5_below_64k.csv",
    "ranks_6_64_below_64k.csv",
    "ranks_65_128_below_13k.csv",
    "ranks_65_128_13k_to_22k.csv",
];

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Parse a file of digests in the form of `data/pinned.sha256`: every line is
/// `<64 lowercase hex digits><two blanks><bare file name>`, a final newline, no repeat, and
/// exactly the names of the 28 transcripts and the 4 CSV files.
pub fn parse_pins(text: &str) -> R<BTreeMap<String, String>> {
    let body = match text.strip_suffix('\n') {
        Some(b) => b,
        None => return refuse(format!("{}: no final newline", PINS_FILE)),
    };
    let mut pins = BTreeMap::new();
    for line in body.split('\n') {
        let (h, name) = match line.split_once("  ") {
            Some(x) => x,
            None => return refuse(format!("{}: line {:?} is not '<digest>  <file>'", PINS_FILE, line)),
        };
        need(is_hex64(h), || format!("{}: {:?} is not 64 lowercase hexadecimal digits", PINS_FILE, h))?;
        need(!name.is_empty() && !name.contains('/') && !name.contains(' '), || format!("{}: bad file name {:?}", PINS_FILE, name))?;
        need(pins.insert(name.to_string(), h.to_string()).is_none(), || format!("{}: {} is pinned twice", PINS_FILE, name))?;
    }
    let want: Vec<&str> = TRANSCRIPTS.iter().map(|(_, f)| *f).chain(CSV_NAMES.iter().copied()).collect();
    need(pins.len() == want.len() && want.iter().all(|f| pins.contains_key(*f)), || {
        format!("{}: must pin exactly the 28 transcripts and the 4 CSV files, it pins {:?}", PINS_FILE, pins.keys().collect::<Vec<_>>())
    })?;
    Ok(pins)
}

pub struct Inputs {
    /// tag -> transcript text
    pub texts: BTreeMap<String, String>,
    /// file name -> CSV text
    pub csvs: BTreeMap<String, String>,
}

/// Read a file as UTF-8. A refusal names the file and its folder's role (`what`), never the
/// absolute path, so that no path of the machine reaches the transcript.
fn read_utf8(dir: &Path, name: &str, what: &str) -> R<String> {
    let bytes = match fs::read(dir.join(name)) {
        Ok(b) => b,
        Err(e) => return refuse(format!("inventory: cannot read {} in the {}: {}", name, what, e)),
    };
    match String::from_utf8(bytes) {
        Ok(s) => Ok(s),
        Err(_) => refuse(format!("inventory: {} in the {} is not UTF-8", name, what)),
    }
}

/// Read and authenticate every input. `pinned` false is a test mode (digests printed, not
/// compared with the pins); the transcript then says so on its second line and is not a
/// certificate.
pub fn load(tdir: &Path, mdir: &Path, pinned: bool, log: &mut Vec<String>) -> R<Inputs> {
    let pins = parse_pins(PINS_TEXT)?;
    log.push(format!("  pins: {} of this crate, {} digests, its own SHA-256 {}", PINS_FILE, pins.len(), sha256_hex(PINS_TEXT.as_bytes())));
    let mut texts = BTreeMap::new();
    for (tag, file) in TRANSCRIPTS.iter() {
        let want = &pins[*file];
        let text = read_utf8(tdir, file, "transcript folder")?;
        let got = sha256_hex(text.as_bytes());
        if pinned {
            need(&got == want, || format!("inventory: transcript {} has SHA-256 {}, pinned {}", file, got, want))?;
        }
        log.push(format!("  {:<24} {} bytes  sha256 {}  {}", file, text.len(), got, if pinned { "= pinned" } else { "(UNPINNED)" }));
        texts.insert(tag.to_string(), text);
    }
    // The manifest of the export: exactly the four files, two fields per line.
    let sums = read_utf8(mdir, "SHA256SUMS", "machine-file folder")?;
    let mut listed: BTreeMap<String, String> = BTreeMap::new();
    for line in sums.lines() {
        let f: Vec<&str> = line.split_whitespace().collect();
        need(f.len() == 2, || format!("inventory: SHA256SUMS line {:?} has {} fields, not 2", line, f.len()))?;
        need(is_hex64(f[0]), || format!("inventory: SHA256SUMS digest {:?} is not 64 lowercase hexadecimal digits", f[0]))?;
        need(!f[1].contains('/'), || format!("inventory: SHA256SUMS names a path {:?}", f[1]))?;
        need(listed.insert(f[1].to_string(), f[0].to_string()).is_none(), || format!("inventory: SHA256SUMS lists {} twice", f[1]))?;
    }
    need(listed.len() == 4 && CSV_NAMES.iter().all(|n| listed.contains_key(*n)), || {
        format!("inventory: SHA256SUMS must list exactly the four CSV files, it lists {:?}", listed.keys().collect::<Vec<_>>())
    })?;
    let mut csvs = BTreeMap::new();
    for name in CSV_NAMES.iter() {
        let want = &pins[*name];
        let text = read_utf8(mdir, name, "machine-file folder")?;
        let got = sha256_hex(text.as_bytes());
        need(&got == &listed[*name], || format!("inventory: {} has SHA-256 {}, SHA256SUMS says {}", name, got, listed[*name]))?;
        if pinned {
            need(&got == want, || format!("inventory: {} has SHA-256 {}, pinned {}", name, got, want))?;
        }
        log.push(format!("  {:<32} {} bytes  sha256 {}  = SHA256SUMS{}", name, text.len(), got, if pinned { " = pinned" } else { " (UNPINNED)" }));
        csvs.insert(name.to_string(), text);
    }
    Ok(Inputs { texts, csvs })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_pins_file_parses() {
        let p = parse_pins(PINS_TEXT).unwrap();
        assert_eq!(p.len(), 32);
        assert_eq!(p["sparse-5.txt"], "1e9d34916894fa229c15ea407f87c2f3bcf52950b3694da3f17251e9ce24edeb");
    }

    #[test]
    fn a_bad_pins_file_is_refused() {
        let good = PINS_TEXT.to_string();
        assert!(parse_pins(&good.replacen("  sparse-5.txt", " sparse-5.txt", 1)).is_err());
        assert!(parse_pins(good.trim_end()).is_err());
        let first = good.lines().next().unwrap().to_string();
        assert!(parse_pins(&format!("{}{}\n", good, first)).is_err()); // a repeat
        assert!(parse_pins(&good.replacen(&first, &first.to_uppercase(), 1)).is_err());
        let fewer: String = good.lines().skip(1).map(|l| format!("{}\n", l)).collect();
        assert!(parse_pins(&fewer).is_err());
    }
}
