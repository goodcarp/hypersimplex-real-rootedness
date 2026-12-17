//! join: see src/app.rs.
//!
//!   join all [OPTIONS]
//!   join join [--unconditional | --allow-assumed | --missing] [OPTIONS]
//!   join digests [OPTIONS]

fn main() -> std::process::ExitCode {
    join::app::main_entry()
}
