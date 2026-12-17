//! The statement of the domain of both certificates, in one place.
//!
//! Every domain constant of the two certificates is stated here once: the
//! corner, the cuts U and Y, the band width, H_J, the start indices and the
//! tail index of the wave sums, the final bounds on M, and the owner's domain
//! (c >= 8, n >= 900 c^2, |a| <= 4 sqrt n). The computation (density.rs,
//! tail.rs) takes the corner, the cuts, H_J and the tail index from here. Some
//! formulas write sqrt(d_min) = 30 and the bound 4 of |a| <= 4 sqrt n as
//! literals; those formulas are left as they are, and the closing check
//! (closing.rs) recomputes the quantities that contain them from the
//! constants here and refuses if they differ. The RESULT domain text is
//! formatted from this statement, and the closing check verifies the records
//! of the run against this statement (not against the list of what ran).
//!
//! The source of each constant: the reading copy, Part H, H.1 (the statement:
//! c >= 8, n >= 900 c^2, |a| <= 4 sqrt n; d_min = 900, n_min = 57600, U = 2,
//! Y = 6), H.13 (H_J = .09, e0 = H_J/(2 d_min)), H.16 (the wave sums from
//! h = 0, the sum of the other waves from h = 1, the geometric tail from
//! h = 10), H.21 (the bands [i/2, (i+1)/2], i = 4..11), H.1 and H.18 (the
//! final bounds .019 < M < 6); and the Lean owner `density` (Ownership.lean,
//! Owner.dom .density: 8 <= c, 900 c^2 <= n, |t| <= 4).

use crate::cover::Q;

/// The corner (H.1): d = d_min, n = n_min, c = c_min.
pub const D_MIN: i64 = 900;
pub const N_MIN: i64 = 57600;
pub const C_MIN: i64 = 8;
/// sqrt(d_min), written as the literal 30 in several formulas (H.1 (ii)).
pub const SQRT_D_MIN: i64 = 30;
/// The owner's domain: c >= C_MIN, n >= N_OVER_C2 * c^2, |a| <= A_OVER_SQRT_N * sqrt n.
pub const N_OVER_C2: i64 = 900;
pub const A_OVER_SQRT_N: i64 = 4;
/// The inner and outer cuts on |y|/c (H.1).
pub const U_CUT: i64 = 2;
pub const Y_CUT: i64 = 6;
/// The bands of H.21 have width 1/BAND_DEN: [i/BAND_DEN, (i+1)/BAND_DEN].
pub const BAND_DEN: i64 = 2;
/// H_J (H.13), as the decimal the program parses.
pub const H_J: &str = ".09";
/// The first index of the geometric tail of every wave sum (H.16).
pub const WAVE_TAIL_FROM: i64 = 10;
/// The wave sums of H.16, in the order of the run: (name, start index).
pub const WAVES: [(&str, i64); 3] = [("S_0 (M0)", 0), ("S_1 (M1)", 0), ("S_oth (other)", 1)];
/// The final bounds of density-tail-5 (H.18, H.23): lower_final > M_LOWER, M upper < M_UPPER.
pub const M_LOWER: &str = ".019";
pub const M_UPPER: &str = "6";

/// The bands as the statement gives them: (i, [i/BAND_DEN, (i+1)/BAND_DEN]) for
/// i = U BAND_DEN .. Y BAND_DEN - 1.
pub fn bands() -> Vec<(i64, Q, Q)> {
    ((U_CUT * BAND_DEN)..(Y_CUT * BAND_DEN)).map(|i| (i, (i, BAND_DEN), (i + 1, BAND_DEN))).collect()
}

/// The corners the certificates evaluate (one: no subdivision).
pub fn corners() -> Vec<(i64, i64, i64)> {
    vec![(D_MIN, N_MIN, C_MIN)]
}

/// The relations between the constants that the statement asserts. A failure
/// is a refusal (closing check).
pub fn self_check() -> Result<(), String> {
    if N_MIN != D_MIN * C_MIN * C_MIN {
        return Err(format!("n_min = {} is not d_min c_min^2 = {}", N_MIN, D_MIN * C_MIN * C_MIN));
    }
    if SQRT_D_MIN * SQRT_D_MIN != D_MIN {
        return Err(format!("{}^2 is not d_min = {}", SQRT_D_MIN, D_MIN));
    }
    if N_OVER_C2 != D_MIN {
        return Err(format!("the owner's n >= {} c^2 does not have its least d at the corner d = {}", N_OVER_C2, D_MIN));
    }
    if !(0 < U_CUT && U_CUT < Y_CUT && BAND_DEN > 0) {
        return Err("the cuts or the band width are malformed".to_string());
    }
    if WAVES[0].1 != WAVES[1].1 {
        return Err("the domain text names one start index for S_0 and S_1".to_string());
    }
    if WAVES.iter().any(|w| w.1 < 0 || w.1 > WAVE_TAIL_FROM) {
        return Err("a wave sum starts outside 0..T".to_string());
    }
    Ok(())
}

/// "(d, n, c) = (900, 57600, 8)".
pub fn corner_text() -> String {
    format!("(d, n, c) = ({}, {}, {})", D_MIN, N_MIN, C_MIN)
}

/// "U = 2, Y = 6, H_J = .09, e0 = .09/1800".
pub fn cuts_text() -> String {
    format!("U = {}, Y = {}, H_J = {}, e0 = {}/{}", U_CUT, Y_CUT, H_J, H_J, 2 * D_MIN)
}

/// "6 sqrt5/30": the local radius 6 sqrt(1 + U^2)/sqrt(d_min).
pub fn rho_loc_text() -> String {
    format!("6 sqrt{}/{}", 1 + U_CUT * U_CUT, SQRT_D_MIN)
}

/// "4.001 sqrt37/30": the radius at Y, 4.001 sqrt(1 + Y^2)/sqrt(d_min).
pub fn rho_y_text() -> String {
    format!("4.001 sqrt{}/{}", 1 + Y_CUT * Y_CUT, SQRT_D_MIN)
}

/// "h = 0..9 (h = 1..9 for S_oth) term by term and h >= 10 by the geometric tail".
pub fn waves_text() -> String {
    format!(
        "h = {}..{} (h = {}..{} for S_oth) term by term and h >= {} by the geometric tail",
        WAVES[0].1,
        WAVE_TAIL_FROM - 1,
        WAVES[2].1,
        WAVE_TAIL_FROM - 1,
        WAVE_TAIL_FROM
    )
}

/// The owner's domain and the hand argument that reaches it. This clause names
/// arguments of the copy that the program does not check, and says so.
pub fn extension_text() -> String {
    format!(
        "the extension to every c >= {}, n >= {} c^2 (with |a| <= {} sqrt n) is the hand argument of the copy's \
         step H.24, which this program does not check; the step from these corner inequalities to bounds on M \
         is the hand analysis of the copy's steps H.1 to H.23, which this program does not check either",
        C_MIN, N_OVER_C2, A_OVER_SQRT_N
    )
}

/// The domain line of the transcript header.
pub fn header_text() -> String {
    format!(
        "domain: the single corner {}, as in the copy (H.1, H.24); the extension to c >= {}, d >= {} is by the \
         monotone directions of H.24 (by hand, in no program)",
        corner_text(),
        C_MIN,
        D_MIN
    )
}
