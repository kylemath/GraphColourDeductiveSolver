import FastTangleData586

/-! # FastTangleCertShard09: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard09 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_0 cf_0
          else
            if i < 2 then
              checkLinearCMCert dict74Exec word_10 ms_10 cf_10 eqR_10 eqI_10 lbl_10
            else
              checkWheelDCert cf_20
        else
          if i < 4 then
            checkLinearCFCert dict74Exec word_42 ms_42 cf_42 eqR_42 eqI_42 lbl_42
          else
            if i < 5 then
              checkLinearDCert dict74Exec word_66 cf_66
            else
              checkLinearCFCert dict74Exec word_74 ms_74 cf_74 eqR_74 eqI_74 lbl_74
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_81 cf_81
          else
            if i < 8 then
              checkLinearCFCert dict74Exec word_111 ms_111 cf_111 eqR_111 eqI_111 lbl_111
            else
              checkLinearCFCert dict74Exec word_118 ms_118 cf_118 eqR_118 eqI_118 lbl_118
        else
          if i < 10 then
            checkLinearCFCert dict74Exec word_128 ms_128 cf_128 eqR_128 eqI_128 lbl_128
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_137 ms_137 cf_137 eqR_137 eqI_137 lbl_137
            else
              checkLinearDCert dict74Exec word_157 cf_157
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearCFCert dict74Exec word_159 ms_159 cf_159 eqR_159 eqI_159 lbl_159
          else
            if i < 14 then
              checkLinearCMCert dict74Exec word_165 ms_165 cf_165 eqR_165 eqI_165 lbl_165
            else
              checkLinearDCert dict74Exec word_175 cf_175
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_192 ms_192 cf_192 eqR_192 eqI_192 lbl_192
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_198 ms_198 cf_198 eqR_198 eqI_198 lbl_198
            else
              checkLinearCFCert dict74Exec word_221 ms_221 cf_221 eqR_221 eqI_221 lbl_221
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_228 ms_228 cf_228 eqR_228 eqI_228 lbl_228
          else
            if i < 20 then
              checkLinearCMCert dict74Exec word_258 ms_258 cf_258 eqR_258 eqI_258 lbl_258
            else
              checkLinearCFCert dict74Exec word_263 ms_263 cf_263 eqR_263 eqI_263 lbl_263
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_286 ms_286 cf_286 eqR_286 eqI_286 lbl_286
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_291 ms_291 cf_291 eqR_291 eqI_291 lbl_291
            else
              checkLinearDCert dict74Exec word_313 cf_313
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_320 ms_320 cf_320 eqR_320 eqI_320 lbl_320
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_326 ms_326 cf_326 eqR_326 eqI_326 lbl_326
            else
              checkLinearDCert dict74Exec word_334 cf_334
        else
          if i < 28 then
            checkLinearCFCert dict74Exec word_339 ms_339 cf_339 eqR_339 eqI_339 lbl_339
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_352 ms_352 cf_352 eqR_352 eqI_352 lbl_352
            else
              checkLinearCFCert dict74Exec word_358 ms_358 cf_358 eqR_358 eqI_358 lbl_358
      else
        if i < 33 then
          if i < 31 then
            checkLinearCFCert dict74Exec word_384 ms_384 cf_384 eqR_384 eqI_384 lbl_384
          else
            if i < 32 then
              checkBowtieDCert dict74Exec bword_392 cf_392
            else
              checkLinearDCert dict74Exec word_399 cf_399
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_409 ms_409 cf_409 eqR_409 eqI_409 lbl_409
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_431 ms_431 cf_431 eqR_431 eqI_431 lbl_431
            else
              checkLinearCFCert dict74Exec word_442 ms_442 cf_442 eqR_442 eqI_442 lbl_442
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_460 ms_460 cf_460 eqR_460 eqI_460 lbl_460
          else
            if i < 38 then
              checkLinearCMCert dict74Exec word_468 ms_468 cf_468 eqR_468 eqI_468 lbl_468
            else
              checkLinearCFCert dict74Exec word_501 ms_501 cf_501 eqR_501 eqI_501 lbl_501
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_508 ms_508 cf_508 eqR_508 eqI_508 lbl_508
          else
            if i < 41 then
              checkLinearCFCert dict74Exec word_521 ms_521 cf_521 eqR_521 eqI_521 lbl_521
            else
              checkLinearDCert dict74Exec word_528 cf_528
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_561 ms_561 cf_561 eqR_561 eqI_561 lbl_561
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_571 cf_571
            else
              checkLinearDCert dict74Exec word_573 cf_573
        else
          if i < 47 then
            if i < 46 then
              checkLinearCFCert dict74Exec word_578 ms_578 cf_578 eqR_578 eqI_578 lbl_578
            else
              checkLinearCFCert dict74Exec word_592 ms_592 cf_592 eqR_592 eqI_592 lbl_592
          else
            if i < 48 then
              checkLinearCFCert dict74Exec word_602 ms_602 cf_602 eqR_602 eqI_602 lbl_602
            else
              checkLinearCFCert dict74Exec word_613 ms_613 cf_613 eqR_613 eqI_613 lbl_613

theorem shard09_all_ok : (List.range 49).all checkShard09 = true := by
  native_decide

theorem cert_0 : checkLinearDCert dict74Exec word_0 cf_0 = true :=
  (List.all_eq_true.mp shard09_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_10 : checkLinearCMCert dict74Exec word_10 ms_10 cf_10 eqR_10 eqI_10 lbl_10 = true :=
  (List.all_eq_true.mp shard09_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_20 : checkWheelDCert cf_20 = true :=
  (List.all_eq_true.mp shard09_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_42 : checkLinearCFCert dict74Exec word_42 ms_42 cf_42 eqR_42 eqI_42 lbl_42 = true :=
  (List.all_eq_true.mp shard09_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_66 : checkLinearDCert dict74Exec word_66 cf_66 = true :=
  (List.all_eq_true.mp shard09_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_74 : checkLinearCFCert dict74Exec word_74 ms_74 cf_74 eqR_74 eqI_74 lbl_74 = true :=
  (List.all_eq_true.mp shard09_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_81 : checkLinearDCert dict74Exec word_81 cf_81 = true :=
  (List.all_eq_true.mp shard09_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_111 : checkLinearCFCert dict74Exec word_111 ms_111 cf_111 eqR_111 eqI_111 lbl_111 = true :=
  (List.all_eq_true.mp shard09_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_118 : checkLinearCFCert dict74Exec word_118 ms_118 cf_118 eqR_118 eqI_118 lbl_118 = true :=
  (List.all_eq_true.mp shard09_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_128 : checkLinearCFCert dict74Exec word_128 ms_128 cf_128 eqR_128 eqI_128 lbl_128 = true :=
  (List.all_eq_true.mp shard09_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_137 : checkLinearCFCert dict74Exec word_137 ms_137 cf_137 eqR_137 eqI_137 lbl_137 = true :=
  (List.all_eq_true.mp shard09_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_157 : checkLinearDCert dict74Exec word_157 cf_157 = true :=
  (List.all_eq_true.mp shard09_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_159 : checkLinearCFCert dict74Exec word_159 ms_159 cf_159 eqR_159 eqI_159 lbl_159 = true :=
  (List.all_eq_true.mp shard09_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_165 : checkLinearCMCert dict74Exec word_165 ms_165 cf_165 eqR_165 eqI_165 lbl_165 = true :=
  (List.all_eq_true.mp shard09_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_175 : checkLinearDCert dict74Exec word_175 cf_175 = true :=
  (List.all_eq_true.mp shard09_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_192 : checkLinearCFCert dict74Exec word_192 ms_192 cf_192 eqR_192 eqI_192 lbl_192 = true :=
  (List.all_eq_true.mp shard09_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_198 : checkLinearCFCert dict74Exec word_198 ms_198 cf_198 eqR_198 eqI_198 lbl_198 = true :=
  (List.all_eq_true.mp shard09_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_221 : checkLinearCFCert dict74Exec word_221 ms_221 cf_221 eqR_221 eqI_221 lbl_221 = true :=
  (List.all_eq_true.mp shard09_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_228 : checkLinearCFCert dict74Exec word_228 ms_228 cf_228 eqR_228 eqI_228 lbl_228 = true :=
  (List.all_eq_true.mp shard09_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_258 : checkLinearCMCert dict74Exec word_258 ms_258 cf_258 eqR_258 eqI_258 lbl_258 = true :=
  (List.all_eq_true.mp shard09_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_263 : checkLinearCFCert dict74Exec word_263 ms_263 cf_263 eqR_263 eqI_263 lbl_263 = true :=
  (List.all_eq_true.mp shard09_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_286 : checkLinearCFCert dict74Exec word_286 ms_286 cf_286 eqR_286 eqI_286 lbl_286 = true :=
  (List.all_eq_true.mp shard09_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_291 : checkLinearCFCert dict74Exec word_291 ms_291 cf_291 eqR_291 eqI_291 lbl_291 = true :=
  (List.all_eq_true.mp shard09_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_313 : checkLinearDCert dict74Exec word_313 cf_313 = true :=
  (List.all_eq_true.mp shard09_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_320 : checkLinearCFCert dict74Exec word_320 ms_320 cf_320 eqR_320 eqI_320 lbl_320 = true :=
  (List.all_eq_true.mp shard09_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_326 : checkLinearCFCert dict74Exec word_326 ms_326 cf_326 eqR_326 eqI_326 lbl_326 = true :=
  (List.all_eq_true.mp shard09_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_334 : checkLinearDCert dict74Exec word_334 cf_334 = true :=
  (List.all_eq_true.mp shard09_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_339 : checkLinearCFCert dict74Exec word_339 ms_339 cf_339 eqR_339 eqI_339 lbl_339 = true :=
  (List.all_eq_true.mp shard09_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_352 : checkLinearCFCert dict74Exec word_352 ms_352 cf_352 eqR_352 eqI_352 lbl_352 = true :=
  (List.all_eq_true.mp shard09_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_358 : checkLinearCFCert dict74Exec word_358 ms_358 cf_358 eqR_358 eqI_358 lbl_358 = true :=
  (List.all_eq_true.mp shard09_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_384 : checkLinearCFCert dict74Exec word_384 ms_384 cf_384 eqR_384 eqI_384 lbl_384 = true :=
  (List.all_eq_true.mp shard09_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_392 : checkBowtieDCert dict74Exec bword_392 cf_392 = true :=
  (List.all_eq_true.mp shard09_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_399 : checkLinearDCert dict74Exec word_399 cf_399 = true :=
  (List.all_eq_true.mp shard09_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_409 : checkLinearCFCert dict74Exec word_409 ms_409 cf_409 eqR_409 eqI_409 lbl_409 = true :=
  (List.all_eq_true.mp shard09_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_431 : checkLinearCFCert dict74Exec word_431 ms_431 cf_431 eqR_431 eqI_431 lbl_431 = true :=
  (List.all_eq_true.mp shard09_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_442 : checkLinearCFCert dict74Exec word_442 ms_442 cf_442 eqR_442 eqI_442 lbl_442 = true :=
  (List.all_eq_true.mp shard09_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_460 : checkLinearCFCert dict74Exec word_460 ms_460 cf_460 eqR_460 eqI_460 lbl_460 = true :=
  (List.all_eq_true.mp shard09_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_468 : checkLinearCMCert dict74Exec word_468 ms_468 cf_468 eqR_468 eqI_468 lbl_468 = true :=
  (List.all_eq_true.mp shard09_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_501 : checkLinearCFCert dict74Exec word_501 ms_501 cf_501 eqR_501 eqI_501 lbl_501 = true :=
  (List.all_eq_true.mp shard09_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_508 : checkLinearCFCert dict74Exec word_508 ms_508 cf_508 eqR_508 eqI_508 lbl_508 = true :=
  (List.all_eq_true.mp shard09_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_521 : checkLinearCFCert dict74Exec word_521 ms_521 cf_521 eqR_521 eqI_521 lbl_521 = true :=
  (List.all_eq_true.mp shard09_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_528 : checkLinearDCert dict74Exec word_528 cf_528 = true :=
  (List.all_eq_true.mp shard09_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_561 : checkLinearCFCert dict74Exec word_561 ms_561 cf_561 eqR_561 eqI_561 lbl_561 = true :=
  (List.all_eq_true.mp shard09_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_571 : checkLinearDCert dict74Exec word_571 cf_571 = true :=
  (List.all_eq_true.mp shard09_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_573 : checkLinearDCert dict74Exec word_573 cf_573 = true :=
  (List.all_eq_true.mp shard09_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_578 : checkLinearCFCert dict74Exec word_578 ms_578 cf_578 eqR_578 eqI_578 lbl_578 = true :=
  (List.all_eq_true.mp shard09_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_592 : checkLinearCFCert dict74Exec word_592 ms_592 cf_592 eqR_592 eqI_592 lbl_592 = true :=
  (List.all_eq_true.mp shard09_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_602 : checkLinearCFCert dict74Exec word_602 ms_602 cf_602 eqR_602 eqI_602 lbl_602 = true :=
  (List.all_eq_true.mp shard09_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_613 : checkLinearCFCert dict74Exec word_613 ms_613 cf_613 eqR_613 eqI_613 lbl_613 = true :=
  (List.all_eq_true.mp shard09_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
