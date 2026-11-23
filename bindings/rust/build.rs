// Where to find the library, and nothing more: building it is the Makefile's job (`make build/libfahrdraw.dylib`), so that there
// are not two builds that can disagree about what was built.
//
//     FAHRDRAW_LIB_DIR=/path/to/fahrdraw/build cargo test
//
// Without it, ../../build is tried, then the usual system paths.
fn main() {
    let dir = std::env::var("FAHRDRAW_LIB_DIR").unwrap_or_else(|_| {
        let here = std::env::var("CARGO_MANIFEST_DIR").unwrap();
        format!("{here}/../../build")
    });
    println!("cargo:rustc-link-search=native={dir}");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{dir}");
    println!("cargo:rerun-if-env-changed=FAHRDRAW_LIB_DIR");
    println!("cargo:rerun-if-changed={dir}/libfahrdraw.dylib");
    println!("cargo:rustc-link-lib=dylib=fahrdraw");
}
