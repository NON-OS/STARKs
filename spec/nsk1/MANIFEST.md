# The shield device API, NSK1 golden vectors

For each op of `shield_kit` and each status it gives, one request (`.req`) and the response `handle` makes to it (`.resp`), byte for byte; the file name is `op<op>-s<status>-<what>`. The transfer is the user transfer of `air8::shield::user` (as `spec/t1-user/witness.npw`); each refusal edits it once. Status 11 is a public word past the range a proof carries (an amount at or past 2^61, an asset limb past its bits), refused by the checks before any proving. Status 10 (the prover refused a transfer that passed the checks) has no vector: no such transfer is known. Op 4 proves from the fixed entropy `nsk1 golden vector, fixed bytes.`, so its proof reproduces; op 5 verifies that proof, and refuses it with one bit flipped. Written by `emit_nsk1` of `t1lab`; the shield_kit tests replay each request.

| case | request bytes | response bytes | keccak256 of the response |
|---|---|---|---|
| op1-s0-check | 3084 | 12 | `5b01d55a663d6885c45ed47c40ee13291780c184a4504144938347713ec8b68a` |
| op1-s1-truncated | 112 | 12 | `fd9be50576768b2ea819f366e67817865bdfdbfac5f359bdc908060dfd5dc570` |
| op1-s11-amount-past-limit | 3084 | 12 | `12cc81807c9a631fc5a135c9c9582cc6ba142fc686cc61b84019aa0750697710` |
| op1-s2-path-0 | 3084 | 12 | `297f5614e5931321576639c026369927be981fa040f0944aea36763c56acb8ef` |
| op1-s3-path-1 | 3084 | 12 | `23735a280bcb06239e2d70d631ff531a01fb323bd52b77a7509bbc32140b1fc8` |
| op1-s4-insert-root | 3084 | 12 | `97b9c8fb69f0a855168eb3a570b135bd17fb31bbda13d3eaa45d13bd1da7fd2a` |
| op1-s5-spent-0 | 3116 | 12 | `5a4b151c26fba2ee984c404a4b4f5110a9cd159be5f4fad81be73e4513197ea1` |
| op1-s6-spent-1 | 3116 | 12 | `9c57cb28d70ab9a1c71bcfeb18e8a2b285f7d4e83fa7345a8c1cdcc293bc065b` |
| op1-s64-bad-magic | 12 | 12 | `3699d58334390bb39f8c63852ee2bce8f31291116ea7cd40d1e80bb9667d8e75` |
| op1-s64-flags | 12 | 12 | `3699d58334390bb39f8c63852ee2bce8f31291116ea7cd40d1e80bb9667d8e75` |
| op1-s64-length | 13 | 12 | `3699d58334390bb39f8c63852ee2bce8f31291116ea7cd40d1e80bb9667d8e75` |
| op1-s7-position-0 | 3084 | 12 | `3fee212ff25fae8ca0fc9843bec9a3f234986f2f73026e1a4a80c7015f216c82` |
| op1-s8-position-1 | 3084 | 12 | `b99075335544f002909f0bf9043129bc3f5d5ed4d920e3b8cb522dd608a4b72d` |
| op1-s9-unbalanced | 3084 | 12 | `b07916c7e38c4efb2f1b8c681951a045ddf38c256e55e2bc045ac0f131ea876e` |
| op2-s0-words | 3084 | 652 | `bb2b9e779749b77f663c58129cb735948e27d0efabce6bc2971d2d213cfd9d80` |
| op2-s1-truncated | 112 | 12 | `fd9be50576768b2ea819f366e67817865bdfdbfac5f359bdc908060dfd5dc570` |
| op2-s11-amount-past-limit | 3084 | 12 | `12cc81807c9a631fc5a135c9c9582cc6ba142fc686cc61b84019aa0750697710` |
| op2-s2-path-0 | 3084 | 12 | `297f5614e5931321576639c026369927be981fa040f0944aea36763c56acb8ef` |
| op2-s3-path-1 | 3084 | 12 | `23735a280bcb06239e2d70d631ff531a01fb323bd52b77a7509bbc32140b1fc8` |
| op2-s4-insert-root | 3084 | 12 | `97b9c8fb69f0a855168eb3a570b135bd17fb31bbda13d3eaa45d13bd1da7fd2a` |
| op2-s5-spent-0 | 3116 | 12 | `5a4b151c26fba2ee984c404a4b4f5110a9cd159be5f4fad81be73e4513197ea1` |
| op2-s6-spent-1 | 3116 | 12 | `9c57cb28d70ab9a1c71bcfeb18e8a2b285f7d4e83fa7345a8c1cdcc293bc065b` |
| op2-s7-position-0 | 3084 | 12 | `3fee212ff25fae8ca0fc9843bec9a3f234986f2f73026e1a4a80c7015f216c82` |
| op2-s8-position-1 | 3084 | 12 | `b99075335544f002909f0bf9043129bc3f5d5ed4d920e3b8cb522dd608a4b72d` |
| op2-s9-unbalanced | 3084 | 12 | `b07916c7e38c4efb2f1b8c681951a045ddf38c256e55e2bc045ac0f131ea876e` |
| op3-s0-nullifiers | 3084 | 76 | `d12d931cf3cc6798bb667f1eed7ca97e9eedf582d155e96a9107266b7c279101` |
| op3-s1-truncated | 112 | 12 | `fd9be50576768b2ea819f366e67817865bdfdbfac5f359bdc908060dfd5dc570` |
| op3-s11-amount-past-limit | 3084 | 12 | `12cc81807c9a631fc5a135c9c9582cc6ba142fc686cc61b84019aa0750697710` |
| op3-s2-path-0 | 3084 | 12 | `297f5614e5931321576639c026369927be981fa040f0944aea36763c56acb8ef` |
| op3-s3-path-1 | 3084 | 12 | `23735a280bcb06239e2d70d631ff531a01fb323bd52b77a7509bbc32140b1fc8` |
| op3-s4-insert-root | 3084 | 12 | `97b9c8fb69f0a855168eb3a570b135bd17fb31bbda13d3eaa45d13bd1da7fd2a` |
| op3-s5-spent-0 | 3116 | 12 | `5a4b151c26fba2ee984c404a4b4f5110a9cd159be5f4fad81be73e4513197ea1` |
| op3-s6-spent-1 | 3116 | 12 | `9c57cb28d70ab9a1c71bcfeb18e8a2b285f7d4e83fa7345a8c1cdcc293bc065b` |
| op3-s7-position-0 | 3084 | 12 | `3fee212ff25fae8ca0fc9843bec9a3f234986f2f73026e1a4a80c7015f216c82` |
| op3-s8-position-1 | 3084 | 12 | `b99075335544f002909f0bf9043129bc3f5d5ed4d920e3b8cb522dd608a4b72d` |
| op3-s9-unbalanced | 3084 | 12 | `b07916c7e38c4efb2f1b8c681951a045ddf38c256e55e2bc045ac0f131ea876e` |
| op4-s0-prove | 3116 | 52188 | `9e4935f91416bdb33f84b9090979b08a45ddeacf5e50648063690cf5aa9faa04` |
| op4-s1-truncated | 144 | 12 | `fd9be50576768b2ea819f366e67817865bdfdbfac5f359bdc908060dfd5dc570` |
| op4-s11-amount-past-limit | 3116 | 12 | `12cc81807c9a631fc5a135c9c9582cc6ba142fc686cc61b84019aa0750697710` |
| op4-s2-path-0 | 3116 | 12 | `297f5614e5931321576639c026369927be981fa040f0944aea36763c56acb8ef` |
| op4-s3-path-1 | 3116 | 12 | `23735a280bcb06239e2d70d631ff531a01fb323bd52b77a7509bbc32140b1fc8` |
| op4-s4-insert-root | 3116 | 12 | `97b9c8fb69f0a855168eb3a570b135bd17fb31bbda13d3eaa45d13bd1da7fd2a` |
| op4-s5-spent-0 | 3148 | 12 | `5a4b151c26fba2ee984c404a4b4f5110a9cd159be5f4fad81be73e4513197ea1` |
| op4-s6-spent-1 | 3148 | 12 | `9c57cb28d70ab9a1c71bcfeb18e8a2b285f7d4e83fa7345a8c1cdcc293bc065b` |
| op4-s64-short-entropy | 43 | 12 | `3699d58334390bb39f8c63852ee2bce8f31291116ea7cd40d1e80bb9667d8e75` |
| op4-s7-position-0 | 3116 | 12 | `3fee212ff25fae8ca0fc9843bec9a3f234986f2f73026e1a4a80c7015f216c82` |
| op4-s8-position-1 | 3116 | 12 | `b99075335544f002909f0bf9043129bc3f5d5ed4d920e3b8cb522dd608a4b72d` |
| op4-s9-unbalanced | 3116 | 12 | `b07916c7e38c4efb2f1b8c681951a045ddf38c256e55e2bc045ac0f131ea876e` |
| op5-s0-verify | 52828 | 12 | `5b01d55a663d6885c45ed47c40ee13291780c184a4504144938347713ec8b68a` |
| op5-s1-flipped | 52828 | 12 | `fd9be50576768b2ea819f366e67817865bdfdbfac5f359bdc908060dfd5dc570` |
| op5-s64-short-words | 112 | 12 | `3699d58334390bb39f8c63852ee2bce8f31291116ea7cd40d1e80bb9667d8e75` |
| op9-s64-unknown-op | 3084 | 12 | `3699d58334390bb39f8c63852ee2bce8f31291116ea7cd40d1e80bb9667d8e75` |
