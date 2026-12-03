//! The binding against the library, on the shared vectors (tests/make_vectors.py, written to build/vectors.txt by `make`): every
//! answer and every word the reference's. FAHRDRAW_VECTORS names another file.
use std::fs;

fn fields(line: &str) -> Vec<Vec<u64>> {
    line.split('|').map(|f| f.split_whitespace().filter_map(|x| x.parse().ok()).collect()).collect()
}

fn counted(f: &[u64]) -> Vec<u32> {
    f[1..1 + f[0] as usize].iter().map(|&x| x as u32).collect()
}

// A signed number, written as its 32-bit two's complement.
fn s32(v: u64) -> i32 {
    v as u32 as i32
}

fn code<T>(r: Result<T, fahrdraw::Error>) -> u64 {
    match r {
        Ok(_) => 0,
        Err(e) => e.code() as u64,
    }
}

#[test]
fn vectors() {
    let path = std::env::var("FAHRDRAW_VECTORS")
        .unwrap_or_else(|_| format!("{}/../../build/vectors.txt", env!("CARGO_MANIFEST_DIR")));
    let text = fs::read_to_string(&path).expect("no vectors: run `make build/vectors.txt`");
    let (mut tests, mut bad) = (0, 0);
    for line in text.lines() {
        let f = fields(line);
        let good = match line.as_bytes()[0] {
            b'K' => fahrdraw::kernel().unwrap() == counted(&f[1]),
            b'T' => fahrdraw::kernel_tiled().unwrap() == counted(&f[1]),
            b'A' => fahrdraw::angle_table(f[1][0] as u32).unwrap().unwrap_or_default() == counted(&f[2]),
            b'B' => {
                let m = f[1][3] as usize;
                let mut b = fahrdraw::Buffer::new(f[1][0] as u32, f[1][1] as u32, f[1][2] as u32).unwrap();
                for a in &f[2..2 + m] {
                    let u = |k: usize| a[k] as u32;
                    match a[0] {
                        1 => b.clear(u(1)),
                        2 => b.rect(u(1), u(2), u(3), u(4), u(5)),
                        3 => b.tri(u(1), u(2), u(3), u(4), u(5), u(6), u(7)),
                        5 => b.image(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9), u(10), u(11), u(12), u(13), u(14)),
                        6 => b.glyph(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9)),
                        7 => b.paint(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9)),
                        8 => b.clip(u(1), u(2), u(3), u(4)),
                        9 => b.cover(u(1), u(2), u(3), u(4), u(5), u(6), u(7)),
                        10 => b.shape(u(1)),
                        _ => b.blend(u(1)),
                    }
                    .unwrap();
                }
                let want = counted(&f[4 + m]);
                match b.bins(f[2 + m][0] as u32) {
                    Ok((words, longest)) => f[3 + m][0] == 0 && words == want && longest == want[3],
                    Err(e) => f[3 + m][0] == e.code() as u64 && want.is_empty(),
                }
            }
            b'X' => {
                let (s, g, k) = (&f[2], &f[3], &f[4]);
                let glyphs = (0..g[0] as usize)
                    .map(|i| {
                        let e = &g[1 + 8 * i..9 + 8 * i];
                        fahrdraw::Glyph {
                            codepoint: e[0] as u32,
                            gx: e[1] as u32,
                            gy: e[2] as u32,
                            gw: e[3] as u32,
                            gh: e[4] as u32,
                            bx: s32(e[5]),
                            by: s32(e[6]),
                            advance: s32(e[7]),
                        }
                    })
                    .collect();
                let kerns = (0..k[0] as usize)
                    .map(|i| fahrdraw::Kern { left: k[1 + 3 * i] as u32, right: k[2 + 3 * i] as u32, adjust: s32(k[3 + 3 * i]) })
                    .collect();
                let font = fahrdraw::Font::new(s[0] as u32, s[1] as u32, s32(s[2]), glyphs, kerns);
                let bytes: Vec<u8> = counted(&f[5]).iter().map(|&x| x as u8).collect();
                let mut b = fahrdraw::Buffer::new(f[1][0] as u32, f[1][1] as u32, f[1][2] as u32).unwrap();
                for _ in 0..f[1][3] {
                    b.clear(0).unwrap();
                }
                let (r, (px, py)) = match b.text(&font, &bytes, s32(s[3]), s32(s[4]), s[5] as u32) {
                    Ok(p) => (0, p),
                    Err(e) => (e.code() as u64, (0, 0)),
                };
                r == f[6][0] && px == s32(f[6][1]) && py == s32(f[6][2]) && b.words().unwrap() == counted(&f[7])
            }
            b'C' => {
                let have = match fahrdraw::check(&counted(&f[2]), f[1][0] as usize) {
                    Ok(i) => vec![0, i.width as u64, i.height as u64, i.commands as u64],
                    Err(e) => vec![e.code() as u64],
                };
                have == f[3]
            }
            _ => {
                let (w, h, cap, m) = (f[1][0] as u32, f[1][1] as u32, f[1][2] as u32, f[1][3] as usize);
                let mut have = vec![];
                let mut words = vec![];
                match fahrdraw::Buffer::new(w, h, cap) {
                    Err(e) => have.push(e.code() as u64),
                    Ok(mut b) => {
                        have.push(0);
                        for a in &f[2..2 + m] {
                            let u = |k: usize| a[k] as u32;
                            have.push(code(match a[0] {
                                1 => b.clear(u(1)),
                                2 => b.rect(u(1), u(2), u(3), u(4), u(5)),
                                3 => b.tri(u(1), u(2), u(3), u(4), u(5), u(6), u(7)),
                                5 => b.image(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9), u(10), u(11), u(12), u(13), u(14)),
                                6 => b.glyph(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9)),
                                7 => b.paint(u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9)),
                                8 => b.clip(u(1), u(2), u(3), u(4)),
                                9 => b.cover(u(1), u(2), u(3), u(4), u(5), u(6), u(7)),
                                10 => b.shape(u(1)),
                                _ => b.blend(u(1)),
                            }));
                        }
                        words = b.words().unwrap();
                    }
                }
                have == f[2 + m] && words == counted(&f[3 + m])
            }
        };
        tests += 1;
        if !good {
            bad += 1;
            if bad <= 5 {
                eprintln!("WRONG: {}", &line[..line.len().min(160)]);
            }
        }
    }
    println!("{tests} vectors through the Rust binding, {bad} wrong");
    assert_eq!(bad, 0);
}

#[test]
fn errors_name_their_reason() {
    let e = fahrdraw::Buffer::new(0, 1, 100).err().unwrap();
    assert_eq!(e.code(), 2);
    assert_eq!(e.reason(), "size");
    assert_eq!(fahrdraw::init(1 << 20).err(), Some(fahrdraw::Error(10)));
}
