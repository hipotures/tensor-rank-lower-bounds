// Laravel Rust convention: rebuild when migrations change (they are embedded).
fn main() {
    println!("cargo::rerun-if-changed=database/migrations");
    println!("cargo::rerun-if-changed=assets");
}
