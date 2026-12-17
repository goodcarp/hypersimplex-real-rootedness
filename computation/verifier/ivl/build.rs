// Link against the system MPFR and GMP. No headers are read and no C is
// compiled: the binding in src/mpfr.rs is written by hand.
use std::path::Path;

fn main() {
    for dir in ["/usr/local/lib", "/opt/homebrew/lib"] {
        if Path::new(dir).is_dir() {
            println!("cargo:rustc-link-search=native={}", dir);
        }
    }
    println!("cargo:rustc-link-lib=mpfr");
    println!("cargo:rustc-link-lib=gmp");
    println!("cargo:rerun-if-changed=build.rs");
}
