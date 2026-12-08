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

/// Whether the `len` bytes at `ptr` lie inside this module memory. Memory
/// only grows, so a range inside it at entry stays inside it for the call.
/// Every export checks its ranges with this before it reads or writes, so a
/// range past memory is refused, never a trap halfway through a call.
pub(crate) fn inside(ptr: *const u8, len: usize) -> bool {
    #[cfg(target_arch = "wasm32")]
    let end = core::arch::wasm32::memory_size(0).saturating_mul(65536);
    #[cfg(not(target_arch = "wasm32"))]
    let end = usize::MAX;
    (ptr as usize).checked_add(len).is_some_and(|e| e <= end)
}

/// `inside` for `n` u64 words at `ptr`.
pub(crate) fn inside_words(ptr: *const u64, n: usize) -> bool {
    n.checked_mul(8).is_some_and(|len| inside(ptr.cast(), len))
}
