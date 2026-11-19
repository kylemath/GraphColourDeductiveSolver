import FastTangleData586

/-! # FastTangleCertShard04: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard04 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearCMCert dict74Exec word_3 ms_3 cf_3 eqR_3 eqI_3 lbl_3
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_5 cf_5
            else
              checkLinearCMCert dict74Exec word_22 ms_22 cf_22 eqR_22 eqI_22 lbl_22
        else
          if i < 4 then
            checkLinearCMCert dict74Exec word_28 ms_28 cf_28 eqR_28 eqI_28 lbl_28
          else
            if i < 5 then
              checkLinearDCert dict74Exec word_44 cf_44
            else
              checkLinearDCert dict74Exec word_50 cf_50
      else
        if i < 9 then
          if i < 7 then
            checkLinearCFCert dict74Exec word_59 ms_59 cf_59 eqR_59 eqI_59 lbl_59
          else
            if i < 8 then
              checkLinearCMCert dict74Exec word_61 ms_61 cf_61 eqR_61 eqI_61 lbl_61
            else
              checkLinearDCert dict74Exec word_83 cf_83
        else
          if i < 10 then
            checkLinearDCert dict74Exec word_98 cf_98
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_102 ms_102 cf_102 eqR_102 eqI_102 lbl_102
            else
              checkLinearCFCert dict74Exec word_123 ms_123 cf_123 eqR_123 eqI_123 lbl_123
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearCMCert dict74Exec word_142 ms_142 cf_142 eqR_142 eqI_142 lbl_142
          else
            if i < 14 then
              checkLinearCFCert dict74Exec word_152 ms_152 cf_152 eqR_152 eqI_152 lbl_152
            else
              checkLinearCFCert dict74Exec word_171 ms_171 cf_171 eqR_171 eqI_171 lbl_171
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_187 ms_187 cf_187 eqR_187 eqI_187 lbl_187
          else
            if i < 17 then
              checkLinearCFCert dict74Exec word_205 ms_205 cf_205 eqR_205 eqI_205 lbl_205
            else
              checkLinearCFCert dict74Exec word_212 ms_212 cf_212 eqR_212 eqI_212 lbl_212
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_233 ms_233 cf_233 eqR_233 eqI_233 lbl_233
          else
            if i < 20 then
              checkLinearDCert dict74Exec word_243 cf_243
            else
              checkLinearCFCert dict74Exec word_252 ms_252 cf_252 eqR_252 eqI_252 lbl_252
        else
          if i < 22 then
            checkLinearDCert dict74Exec word_271 cf_271
          else
            if i < 23 then
              checkLinearDCert dict74Exec word_279 cf_279
            else
              checkLinearCFCert dict74Exec word_296 ms_296 cf_296 eqR_296 eqI_296 lbl_296
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_308 ms_308 cf_308 eqR_308 eqI_308 lbl_308
          else
            if i < 26 then
              checkLinearCMCert dict74Exec word_329 ms_329 cf_329 eqR_329 eqI_329 lbl_329
            else
              checkLinearCFCert dict74Exec word_344 ms_344 cf_344 eqR_344 eqI_344 lbl_344
        else
          if i < 28 then
            checkLinearDCert dict74Exec word_354 cf_354
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_364 ms_364 cf_364 eqR_364 eqI_364 lbl_364
            else
              checkLinearCFCert dict74Exec word_377 ms_377 cf_377 eqR_377 eqI_377 lbl_377
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_387 cf_387
          else
            if i < 32 then
              checkLinearCFCert dict74Exec word_398 ms_398 cf_398 eqR_398 eqI_398 lbl_398
            else
              checkLinearCFCert dict74Exec word_414 ms_414 cf_414 eqR_414 eqI_414 lbl_414
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_425 ms_425 cf_425 eqR_425 eqI_425 lbl_425
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_426 ms_426 cf_426 eqR_426 eqI_426 lbl_426
            else
              checkLinearCFCert dict74Exec word_443 ms_443 cf_443 eqR_443 eqI_443 lbl_443
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_455 ms_455 cf_455 eqR_455 eqI_455 lbl_455
          else
            if i < 38 then
              checkLinearCMCert dict74Exec word_462 ms_462 cf_462 eqR_462 eqI_462 lbl_462
            else
              checkLinearCFCert dict74Exec word_474 ms_474 cf_474 eqR_474 eqI_474 lbl_474
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_496 ms_496 cf_496 eqR_496 eqI_496 lbl_496
          else
            if i < 41 then
              checkLinearDCert dict74Exec word_511 cf_511
            else
              checkLinearCFCert dict74Exec word_531 ms_531 cf_531 eqR_531 eqI_531 lbl_531
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_539 ms_539 cf_539 eqR_539 eqI_539 lbl_539
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_548 cf_548
            else
              checkLinearDCert dict74Exec word_555 cf_555
        else
          if i < 47 then
            if i < 46 then
              checkLinearCFCert dict74Exec word_585 ms_585 cf_585 eqR_585 eqI_585 lbl_585
            else
              checkLinearCFCert dict74Exec word_591 ms_591 cf_591 eqR_591 eqI_591 lbl_591
          else
            if i < 48 then
              checkLinearDCert dict74Exec word_611 cf_611
            else
              checkLinearDCert dict74Exec word_632 cf_632

theorem shard04_all_ok : (List.range 49).all checkShard04 = true := by
  native_decide

theorem cert_3 : checkLinearCMCert dict74Exec word_3 ms_3 cf_3 eqR_3 eqI_3 lbl_3 = true :=
  (List.all_eq_true.mp shard04_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_5 : checkLinearDCert dict74Exec word_5 cf_5 = true :=
  (List.all_eq_true.mp shard04_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_22 : checkLinearCMCert dict74Exec word_22 ms_22 cf_22 eqR_22 eqI_22 lbl_22 = true :=
  (List.all_eq_true.mp shard04_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_28 : checkLinearCMCert dict74Exec word_28 ms_28 cf_28 eqR_28 eqI_28 lbl_28 = true :=
  (List.all_eq_true.mp shard04_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_44 : checkLinearDCert dict74Exec word_44 cf_44 = true :=
  (List.all_eq_true.mp shard04_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_50 : checkLinearDCert dict74Exec word_50 cf_50 = true :=
  (List.all_eq_true.mp shard04_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_59 : checkLinearCFCert dict74Exec word_59 ms_59 cf_59 eqR_59 eqI_59 lbl_59 = true :=
  (List.all_eq_true.mp shard04_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_61 : checkLinearCMCert dict74Exec word_61 ms_61 cf_61 eqR_61 eqI_61 lbl_61 = true :=
  (List.all_eq_true.mp shard04_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_83 : checkLinearDCert dict74Exec word_83 cf_83 = true :=
  (List.all_eq_true.mp shard04_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_98 : checkLinearDCert dict74Exec word_98 cf_98 = true :=
  (List.all_eq_true.mp shard04_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_102 : checkLinearCFCert dict74Exec word_102 ms_102 cf_102 eqR_102 eqI_102 lbl_102 = true :=
  (List.all_eq_true.mp shard04_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_123 : checkLinearCFCert dict74Exec word_123 ms_123 cf_123 eqR_123 eqI_123 lbl_123 = true :=
  (List.all_eq_true.mp shard04_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_142 : checkLinearCMCert dict74Exec word_142 ms_142 cf_142 eqR_142 eqI_142 lbl_142 = true :=
  (List.all_eq_true.mp shard04_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_152 : checkLinearCFCert dict74Exec word_152 ms_152 cf_152 eqR_152 eqI_152 lbl_152 = true :=
  (List.all_eq_true.mp shard04_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_171 : checkLinearCFCert dict74Exec word_171 ms_171 cf_171 eqR_171 eqI_171 lbl_171 = true :=
  (List.all_eq_true.mp shard04_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_187 : checkLinearCFCert dict74Exec word_187 ms_187 cf_187 eqR_187 eqI_187 lbl_187 = true :=
  (List.all_eq_true.mp shard04_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_205 : checkLinearCFCert dict74Exec word_205 ms_205 cf_205 eqR_205 eqI_205 lbl_205 = true :=
  (List.all_eq_true.mp shard04_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_212 : checkLinearCFCert dict74Exec word_212 ms_212 cf_212 eqR_212 eqI_212 lbl_212 = true :=
  (List.all_eq_true.mp shard04_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_233 : checkLinearCFCert dict74Exec word_233 ms_233 cf_233 eqR_233 eqI_233 lbl_233 = true :=
  (List.all_eq_true.mp shard04_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_243 : checkLinearDCert dict74Exec word_243 cf_243 = true :=
  (List.all_eq_true.mp shard04_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_252 : checkLinearCFCert dict74Exec word_252 ms_252 cf_252 eqR_252 eqI_252 lbl_252 = true :=
  (List.all_eq_true.mp shard04_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_271 : checkLinearDCert dict74Exec word_271 cf_271 = true :=
  (List.all_eq_true.mp shard04_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_279 : checkLinearDCert dict74Exec word_279 cf_279 = true :=
  (List.all_eq_true.mp shard04_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_296 : checkLinearCFCert dict74Exec word_296 ms_296 cf_296 eqR_296 eqI_296 lbl_296 = true :=
  (List.all_eq_true.mp shard04_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_308 : checkLinearCFCert dict74Exec word_308 ms_308 cf_308 eqR_308 eqI_308 lbl_308 = true :=
  (List.all_eq_true.mp shard04_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_329 : checkLinearCMCert dict74Exec word_329 ms_329 cf_329 eqR_329 eqI_329 lbl_329 = true :=
  (List.all_eq_true.mp shard04_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_344 : checkLinearCFCert dict74Exec word_344 ms_344 cf_344 eqR_344 eqI_344 lbl_344 = true :=
  (List.all_eq_true.mp shard04_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_354 : checkLinearDCert dict74Exec word_354 cf_354 = true :=
  (List.all_eq_true.mp shard04_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_364 : checkLinearCFCert dict74Exec word_364 ms_364 cf_364 eqR_364 eqI_364 lbl_364 = true :=
  (List.all_eq_true.mp shard04_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_377 : checkLinearCFCert dict74Exec word_377 ms_377 cf_377 eqR_377 eqI_377 lbl_377 = true :=
  (List.all_eq_true.mp shard04_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_387 : checkLinearDCert dict74Exec word_387 cf_387 = true :=
  (List.all_eq_true.mp shard04_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_398 : checkLinearCFCert dict74Exec word_398 ms_398 cf_398 eqR_398 eqI_398 lbl_398 = true :=
  (List.all_eq_true.mp shard04_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_414 : checkLinearCFCert dict74Exec word_414 ms_414 cf_414 eqR_414 eqI_414 lbl_414 = true :=
  (List.all_eq_true.mp shard04_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_425 : checkLinearCFCert dict74Exec word_425 ms_425 cf_425 eqR_425 eqI_425 lbl_425 = true :=
  (List.all_eq_true.mp shard04_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_426 : checkLinearCFCert dict74Exec word_426 ms_426 cf_426 eqR_426 eqI_426 lbl_426 = true :=
  (List.all_eq_true.mp shard04_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_443 : checkLinearCFCert dict74Exec word_443 ms_443 cf_443 eqR_443 eqI_443 lbl_443 = true :=
  (List.all_eq_true.mp shard04_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_455 : checkLinearCFCert dict74Exec word_455 ms_455 cf_455 eqR_455 eqI_455 lbl_455 = true :=
  (List.all_eq_true.mp shard04_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_462 : checkLinearCMCert dict74Exec word_462 ms_462 cf_462 eqR_462 eqI_462 lbl_462 = true :=
  (List.all_eq_true.mp shard04_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_474 : checkLinearCFCert dict74Exec word_474 ms_474 cf_474 eqR_474 eqI_474 lbl_474 = true :=
  (List.all_eq_true.mp shard04_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_496 : checkLinearCFCert dict74Exec word_496 ms_496 cf_496 eqR_496 eqI_496 lbl_496 = true :=
  (List.all_eq_true.mp shard04_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_511 : checkLinearDCert dict74Exec word_511 cf_511 = true :=
  (List.all_eq_true.mp shard04_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_531 : checkLinearCFCert dict74Exec word_531 ms_531 cf_531 eqR_531 eqI_531 lbl_531 = true :=
  (List.all_eq_true.mp shard04_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_539 : checkLinearCFCert dict74Exec word_539 ms_539 cf_539 eqR_539 eqI_539 lbl_539 = true :=
  (List.all_eq_true.mp shard04_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_548 : checkLinearDCert dict74Exec word_548 cf_548 = true :=
  (List.all_eq_true.mp shard04_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_555 : checkLinearDCert dict74Exec word_555 cf_555 = true :=
  (List.all_eq_true.mp shard04_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_585 : checkLinearCFCert dict74Exec word_585 ms_585 cf_585 eqR_585 eqI_585 lbl_585 = true :=
  (List.all_eq_true.mp shard04_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_591 : checkLinearCFCert dict74Exec word_591 ms_591 cf_591 eqR_591 eqI_591 lbl_591 = true :=
  (List.all_eq_true.mp shard04_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_611 : checkLinearDCert dict74Exec word_611 cf_611 = true :=
  (List.all_eq_true.mp shard04_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_632 : checkLinearDCert dict74Exec word_632 cf_632 = true :=
  (List.all_eq_true.mp shard04_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
