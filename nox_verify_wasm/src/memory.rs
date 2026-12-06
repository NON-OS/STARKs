// NONOS Operating System (AGPL-3.0-or-later)

//! The buffers a page fills and hands back: `nv_alloc` and `nv_free`.

/// Every buffer is 8-byte aligned, so the same call serves the proof bytes
/// and the u64 words.
fn layout(len: usize) -> Option<std::alloc::Layout> {
    std::alloc::Layout::from_size_align(len, 8).ok()
}

/// A buffer of `len` bytes for the page to fill, or null when `len` is 0 or
/// too large to lay out.
#[no_mangle]
pub extern "C" fn nv_alloc(len: usize) -> *mut u8 {
    match layout(len) {
        // SAFETY: a nonzero size and a valid layout.
        Some(l) if len != 0 => unsafe { std::alloc::alloc(l) },
        _ => core::ptr::null_mut(),
    }
}

/// # Safety
/// `ptr` came from `nv_alloc(len)` with this `len` and is not used after.
#[no_mangle]
pub unsafe extern "C" fn nv_free(ptr: *mut u8, len: usize) {
    if let (false, Some(l)) = (ptr.is_null() || len == 0, layout(len)) {
        // SAFETY: the caller's contract: `ptr` is `nv_alloc(len)`'s, with this layout.
        unsafe { std::alloc::dealloc(ptr, l) }
    }
}
