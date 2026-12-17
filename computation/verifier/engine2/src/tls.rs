//! The one place in engine2 that calls C directly: ask MPFR whether it was
//! built thread-safe (with thread-local storage for its caches, flags and
//! exponent range). The worker threads rely on that. The function takes no
//! argument and returns an int (MPFR manual, "Build options"). The library is
//! linked through the ivl crate's build script.

#![allow(unsafe_code)]

use std::os::raw::c_int;

extern "C" {
    fn mpfr_buildopt_tls_p() -> c_int;
}

pub fn mpfr_is_thread_safe() -> bool {
    // SAFETY: a pure query with no arguments and no side effects.
    unsafe { mpfr_buildopt_tls_p() != 0 }
}
