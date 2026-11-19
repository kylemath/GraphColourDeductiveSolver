import FastTangleData586

/-! # FastTangleCertShard06: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard06 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkBowtieDCert dict74Exec bword_7 cf_7
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_15 cf_15
            else
              checkBowtieDCert dict74Exec bword_18 cf_18
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_47 cf_47
          else
            if i < 5 then
              checkLinearCFCert dict74Exec word_48 ms_48 cf_48 eqR_48 eqI_48 lbl_48
            else
              checkLinearCMCert dict74Exec word_63 ms_63 cf_63 eqR_63 eqI_63 lbl_63
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_69 cf_69
          else
            if i < 8 then
              checkLinearCFCert dict74Exec word_79 ms_79 cf_79 eqR_79 eqI_79 lbl_79
            else
              checkLinearDCert dict74Exec word_105 cf_105
        else
          if i < 10 then
            checkWheelDCert cf_108
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_121 ms_121 cf_121 eqR_121 eqI_121 lbl_121
            else
              checkLinearCFCert dict74Exec word_140 ms_140 cf_140 eqR_140 eqI_140 lbl_140
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearDCert dict74Exec word_154 cf_154
          else
            if i < 14 then
              checkLinearCFCert dict74Exec word_169 ms_169 cf_169 eqR_169 eqI_169 lbl_169
            else
              checkLinearCFCert dict74Exec word_189 ms_189 cf_189 eqR_189 eqI_189 lbl_189
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_203 ms_203 cf_203 eqR_203 eqI_203 lbl_203
          else
            if i < 17 then
              checkLinearCMCert dict74Exec word_216 ms_216 cf_216 eqR_216 eqI_216 lbl_216
            else
              checkLinearCFCert dict74Exec word_231 ms_231 cf_231 eqR_231 eqI_231 lbl_231
      else
        if i < 21 then
          if i < 19 then
            checkLinearDCert dict74Exec word_235 cf_235
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_254 ms_254 cf_254 eqR_254 eqI_254 lbl_254
            else
              checkLinearCFCert dict74Exec word_268 ms_268 cf_268 eqR_268 eqI_268 lbl_268
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_282 ms_282 cf_282 eqR_282 eqI_282 lbl_282
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_294 ms_294 cf_294 eqR_294 eqI_294 lbl_294
            else
              checkLinearCFCert dict74Exec word_310 ms_310 cf_310 eqR_310 eqI_310 lbl_310
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_331 ms_331 cf_331 eqR_331 eqI_331 lbl_331
          else
            if i < 26 then
              checkLinearDCert dict74Exec word_343 cf_343
            else
              checkLinearCMCert dict74Exec word_346 ms_346 cf_346 eqR_346 eqI_346 lbl_346
        else
          if i < 28 then
            checkLinearDCert dict74Exec word_348 cf_348
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_361 ms_361 cf_361 eqR_361 eqI_361 lbl_361
            else
              checkLinearCFCert dict74Exec word_380 ms_380 cf_380 eqR_380 eqI_380 lbl_380
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_389 cf_389
          else
            if i < 32 then
              checkLinearCMCert dict74Exec word_393 ms_393 cf_393 eqR_393 eqI_393 lbl_393
            else
              checkLinearCFCert dict74Exec word_412 ms_412 cf_412 eqR_412 eqI_412 lbl_412
        else
          if i < 34 then
            checkLinearDCert dict74Exec word_428 cf_428
          else
            if i < 35 then
              checkLinearDCert dict74Exec word_438 cf_438
            else
              checkLinearDCert dict74Exec word_452 cf_452
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_457 ms_457 cf_457 eqR_457 eqI_457 lbl_457
          else
            if i < 38 then
              checkLinearDCert dict74Exec word_472 cf_472
            else
              checkLinearCFCert dict74Exec word_498 ms_498 cf_498 eqR_498 eqI_498 lbl_498
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_512 ms_512 cf_512 eqR_512 eqI_512 lbl_512
          else
            if i < 41 then
              checkLinearDCert dict74Exec word_517 cf_517
            else
              checkLinearCFCert dict74Exec word_537 ms_537 cf_537 eqR_537 eqI_537 lbl_537
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_551 ms_551 cf_551 eqR_551 eqI_551 lbl_551
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_559 cf_559
            else
              checkLinearDCert dict74Exec word_568 cf_568
        else
          if i < 47 then
            if i < 46 then
              checkLinearCFCert dict74Exec word_581 ms_581 cf_581 eqR_581 eqI_581 lbl_581
            else
              checkLinearCFCert dict74Exec word_587 ms_587 cf_587 eqR_587 eqI_587 lbl_587
          else
            if i < 48 then
              checkLinearDCert dict74Exec word_606 cf_606
            else
              checkLinearCFCert dict74Exec word_618 ms_618 cf_618 eqR_618 eqI_618 lbl_618

theorem shard06_all_ok : (List.range 49).all checkShard06 = true := by
  native_decide

theorem cert_7 : checkBowtieDCert dict74Exec bword_7 cf_7 = true :=
  (List.all_eq_true.mp shard06_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_15 : checkLinearDCert dict74Exec word_15 cf_15 = true :=
  (List.all_eq_true.mp shard06_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_18 : checkBowtieDCert dict74Exec bword_18 cf_18 = true :=
  (List.all_eq_true.mp shard06_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_47 : checkLinearDCert dict74Exec word_47 cf_47 = true :=
  (List.all_eq_true.mp shard06_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_48 : checkLinearCFCert dict74Exec word_48 ms_48 cf_48 eqR_48 eqI_48 lbl_48 = true :=
  (List.all_eq_true.mp shard06_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_63 : checkLinearCMCert dict74Exec word_63 ms_63 cf_63 eqR_63 eqI_63 lbl_63 = true :=
  (List.all_eq_true.mp shard06_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_69 : checkLinearDCert dict74Exec word_69 cf_69 = true :=
  (List.all_eq_true.mp shard06_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_79 : checkLinearCFCert dict74Exec word_79 ms_79 cf_79 eqR_79 eqI_79 lbl_79 = true :=
  (List.all_eq_true.mp shard06_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_105 : checkLinearDCert dict74Exec word_105 cf_105 = true :=
  (List.all_eq_true.mp shard06_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_108 : checkWheelDCert cf_108 = true :=
  (List.all_eq_true.mp shard06_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_121 : checkLinearCFCert dict74Exec word_121 ms_121 cf_121 eqR_121 eqI_121 lbl_121 = true :=
  (List.all_eq_true.mp shard06_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_140 : checkLinearCFCert dict74Exec word_140 ms_140 cf_140 eqR_140 eqI_140 lbl_140 = true :=
  (List.all_eq_true.mp shard06_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_154 : checkLinearDCert dict74Exec word_154 cf_154 = true :=
  (List.all_eq_true.mp shard06_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_169 : checkLinearCFCert dict74Exec word_169 ms_169 cf_169 eqR_169 eqI_169 lbl_169 = true :=
  (List.all_eq_true.mp shard06_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_189 : checkLinearCFCert dict74Exec word_189 ms_189 cf_189 eqR_189 eqI_189 lbl_189 = true :=
  (List.all_eq_true.mp shard06_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_203 : checkLinearCFCert dict74Exec word_203 ms_203 cf_203 eqR_203 eqI_203 lbl_203 = true :=
  (List.all_eq_true.mp shard06_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_216 : checkLinearCMCert dict74Exec word_216 ms_216 cf_216 eqR_216 eqI_216 lbl_216 = true :=
  (List.all_eq_true.mp shard06_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_231 : checkLinearCFCert dict74Exec word_231 ms_231 cf_231 eqR_231 eqI_231 lbl_231 = true :=
  (List.all_eq_true.mp shard06_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_235 : checkLinearDCert dict74Exec word_235 cf_235 = true :=
  (List.all_eq_true.mp shard06_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_254 : checkLinearCFCert dict74Exec word_254 ms_254 cf_254 eqR_254 eqI_254 lbl_254 = true :=
  (List.all_eq_true.mp shard06_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_268 : checkLinearCFCert dict74Exec word_268 ms_268 cf_268 eqR_268 eqI_268 lbl_268 = true :=
  (List.all_eq_true.mp shard06_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_282 : checkLinearCFCert dict74Exec word_282 ms_282 cf_282 eqR_282 eqI_282 lbl_282 = true :=
  (List.all_eq_true.mp shard06_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_294 : checkLinearCFCert dict74Exec word_294 ms_294 cf_294 eqR_294 eqI_294 lbl_294 = true :=
  (List.all_eq_true.mp shard06_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_310 : checkLinearCFCert dict74Exec word_310 ms_310 cf_310 eqR_310 eqI_310 lbl_310 = true :=
  (List.all_eq_true.mp shard06_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_331 : checkLinearCFCert dict74Exec word_331 ms_331 cf_331 eqR_331 eqI_331 lbl_331 = true :=
  (List.all_eq_true.mp shard06_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_343 : checkLinearDCert dict74Exec word_343 cf_343 = true :=
  (List.all_eq_true.mp shard06_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_346 : checkLinearCMCert dict74Exec word_346 ms_346 cf_346 eqR_346 eqI_346 lbl_346 = true :=
  (List.all_eq_true.mp shard06_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_348 : checkLinearDCert dict74Exec word_348 cf_348 = true :=
  (List.all_eq_true.mp shard06_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_361 : checkLinearCFCert dict74Exec word_361 ms_361 cf_361 eqR_361 eqI_361 lbl_361 = true :=
  (List.all_eq_true.mp shard06_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_380 : checkLinearCFCert dict74Exec word_380 ms_380 cf_380 eqR_380 eqI_380 lbl_380 = true :=
  (List.all_eq_true.mp shard06_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_389 : checkLinearDCert dict74Exec word_389 cf_389 = true :=
  (List.all_eq_true.mp shard06_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_393 : checkLinearCMCert dict74Exec word_393 ms_393 cf_393 eqR_393 eqI_393 lbl_393 = true :=
  (List.all_eq_true.mp shard06_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_412 : checkLinearCFCert dict74Exec word_412 ms_412 cf_412 eqR_412 eqI_412 lbl_412 = true :=
  (List.all_eq_true.mp shard06_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_428 : checkLinearDCert dict74Exec word_428 cf_428 = true :=
  (List.all_eq_true.mp shard06_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_438 : checkLinearDCert dict74Exec word_438 cf_438 = true :=
  (List.all_eq_true.mp shard06_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_452 : checkLinearDCert dict74Exec word_452 cf_452 = true :=
  (List.all_eq_true.mp shard06_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_457 : checkLinearCFCert dict74Exec word_457 ms_457 cf_457 eqR_457 eqI_457 lbl_457 = true :=
  (List.all_eq_true.mp shard06_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_472 : checkLinearDCert dict74Exec word_472 cf_472 = true :=
  (List.all_eq_true.mp shard06_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_498 : checkLinearCFCert dict74Exec word_498 ms_498 cf_498 eqR_498 eqI_498 lbl_498 = true :=
  (List.all_eq_true.mp shard06_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_512 : checkLinearCFCert dict74Exec word_512 ms_512 cf_512 eqR_512 eqI_512 lbl_512 = true :=
  (List.all_eq_true.mp shard06_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_517 : checkLinearDCert dict74Exec word_517 cf_517 = true :=
  (List.all_eq_true.mp shard06_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_537 : checkLinearCFCert dict74Exec word_537 ms_537 cf_537 eqR_537 eqI_537 lbl_537 = true :=
  (List.all_eq_true.mp shard06_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_551 : checkLinearCFCert dict74Exec word_551 ms_551 cf_551 eqR_551 eqI_551 lbl_551 = true :=
  (List.all_eq_true.mp shard06_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_559 : checkLinearDCert dict74Exec word_559 cf_559 = true :=
  (List.all_eq_true.mp shard06_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_568 : checkLinearDCert dict74Exec word_568 cf_568 = true :=
  (List.all_eq_true.mp shard06_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_581 : checkLinearCFCert dict74Exec word_581 ms_581 cf_581 eqR_581 eqI_581 lbl_581 = true :=
  (List.all_eq_true.mp shard06_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_587 : checkLinearCFCert dict74Exec word_587 ms_587 cf_587 eqR_587 eqI_587 lbl_587 = true :=
  (List.all_eq_true.mp shard06_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_606 : checkLinearDCert dict74Exec word_606 cf_606 = true :=
  (List.all_eq_true.mp shard06_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_618 : checkLinearCFCert dict74Exec word_618 ms_618 cf_618 eqR_618 eqI_618 lbl_618 = true :=
  (List.all_eq_true.mp shard06_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
