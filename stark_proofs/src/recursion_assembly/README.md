# stark_proofs/src/recursion_assembly

Format 7's witness-mode recursion assembly: nine regions and their grand-product bindings, one
region or binding family a file. `build.rs` assembles the wired AIR and witness from a real inner
join-split proof; `tamper.rs` names the forgeries the reject gate must catch; `inner/` proves the
join-split and builds without `std`; `groups/` packs wired columns into grand-product groups.
