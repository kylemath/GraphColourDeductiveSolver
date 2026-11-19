import FastTangleData586

/-! # FastTangleCertShard03: Consolidated Parallel Shard Certificate (49 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard03 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_2 cf_2
          else
            if i < 2 then
              checkLinearDCert dict74Exec word_6 cf_6
            else
              checkLinearDCert dict74Exec word_21 cf_21
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_29 cf_29
          else
            if i < 5 then
              checkLinearDCert dict74Exec word_36 cf_36
            else
              checkLinearCFCert dict74Exec word_51 ms_51 cf_51 eqR_51 eqI_51 lbl_51
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_58 cf_58
          else
            if i < 8 then
              checkLinearCMCert dict74Exec word_82 ms_82 cf_82 eqR_82 eqI_82 lbl_82
            else
              checkLinearDCert dict74Exec word_84 cf_84
        else
          if i < 10 then
            checkLinearDCert dict74Exec word_97 cf_97
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_101 ms_101 cf_101 eqR_101 eqI_101 lbl_101
            else
              checkLinearCFCert dict74Exec word_124 ms_124 cf_124 eqR_124 eqI_124 lbl_124
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearCFCert dict74Exec word_143 ms_143 cf_143 eqR_143 eqI_143 lbl_143
          else
            if i < 14 then
              checkLinearDCert dict74Exec word_150 cf_150
            else
              checkLinearCFCert dict74Exec word_177 ms_177 cf_177 eqR_177 eqI_177 lbl_177
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_186 ms_186 cf_186 eqR_186 eqI_186 lbl_186
          else
            if i < 17 then
              checkLinearCMCert dict74Exec word_206 ms_206 cf_206 eqR_206 eqI_206 lbl_206
            else
              checkLinearDCert dict74Exec word_207 cf_207
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_234 ms_234 cf_234 eqR_234 eqI_234 lbl_234
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_241 ms_241 cf_241 eqR_241 eqI_241 lbl_241
            else
              checkLinearCFCert dict74Exec word_244 ms_244 cf_244 eqR_244 eqI_244 lbl_244
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_251 ms_251 cf_251 eqR_251 eqI_251 lbl_251
          else
            if i < 23 then
              checkLinearDCert dict74Exec word_272 cf_272
            else
              checkLinearCFCert dict74Exec word_277 ms_277 cf_277 eqR_277 eqI_277 lbl_277
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearCFCert dict74Exec word_297 ms_297 cf_297 eqR_297 eqI_297 lbl_297
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_307 ms_307 cf_307 eqR_307 eqI_307 lbl_307
            else
              checkLinearCMCert dict74Exec word_342 ms_342 cf_342 eqR_342 eqI_342 lbl_342
        else
          if i < 28 then
            checkLinearDCert dict74Exec word_362 cf_362
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_365 ms_365 cf_365 eqR_365 eqI_365 lbl_365
            else
              checkLinearCFCert dict74Exec word_376 ms_376 cf_376 eqR_376 eqI_376 lbl_376
      else
        if i < 33 then
          if i < 31 then
            checkLinearDCert dict74Exec word_386 cf_386
          else
            if i < 32 then
              checkLinearDCert dict74Exec word_400 cf_400
            else
              checkLinearDCert dict74Exec word_415 cf_415
        else
          if i < 34 then
            checkLinearDCert dict74Exec word_422 cf_422
          else
            if i < 35 then
              checkLinearDCert dict74Exec word_424 cf_424
            else
              checkLinearCFCert dict74Exec word_444 ms_444 cf_444 eqR_444 eqI_444 lbl_444
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_454 ms_454 cf_454 eqR_454 eqI_454 lbl_454
          else
            if i < 38 then
              checkLinearCFCert dict74Exec word_464 ms_464 cf_464 eqR_464 eqI_464 lbl_464
            else
              checkLinearCFCert dict74Exec word_475 ms_475 cf_475 eqR_475 eqI_475 lbl_475
        else
          if i < 40 then
            checkLinearDCert dict74Exec word_491 cf_491
          else
            if i < 41 then
              checkLinearDCert dict74Exec word_495 cf_495
            else
              checkLinearCFCert dict74Exec word_527 ms_527 cf_527 eqR_527 eqI_527 lbl_527
      else
        if i < 45 then
          if i < 43 then
            checkLinearCFCert dict74Exec word_532 ms_532 cf_532 eqR_532 eqI_532 lbl_532
          else
            if i < 44 then
              checkLinearCMCert dict74Exec word_544 ms_544 cf_544 eqR_544 eqI_544 lbl_544
            else
              checkLinearCFCert dict74Exec word_546 ms_546 cf_546 eqR_546 eqI_546 lbl_546
        else
          if i < 47 then
            if i < 46 then
              checkLinearCFCert dict74Exec word_584 ms_584 cf_584 eqR_584 eqI_584 lbl_584
            else
              checkLinearDCert dict74Exec word_597 cf_597
          else
            if i < 48 then
              checkLinearDCert dict74Exec word_615 cf_615
            else
              checkLinearDCert dict74Exec word_623 cf_623

theorem shard03_all_ok : (List.range 49).all checkShard03 = true := by
  native_decide

theorem cert_2 : checkLinearDCert dict74Exec word_2 cf_2 = true :=
  (List.all_eq_true.mp shard03_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_6 : checkLinearDCert dict74Exec word_6 cf_6 = true :=
  (List.all_eq_true.mp shard03_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_21 : checkLinearDCert dict74Exec word_21 cf_21 = true :=
  (List.all_eq_true.mp shard03_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_29 : checkLinearDCert dict74Exec word_29 cf_29 = true :=
  (List.all_eq_true.mp shard03_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_36 : checkLinearDCert dict74Exec word_36 cf_36 = true :=
  (List.all_eq_true.mp shard03_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_51 : checkLinearCFCert dict74Exec word_51 ms_51 cf_51 eqR_51 eqI_51 lbl_51 = true :=
  (List.all_eq_true.mp shard03_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_58 : checkLinearDCert dict74Exec word_58 cf_58 = true :=
  (List.all_eq_true.mp shard03_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_82 : checkLinearCMCert dict74Exec word_82 ms_82 cf_82 eqR_82 eqI_82 lbl_82 = true :=
  (List.all_eq_true.mp shard03_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_84 : checkLinearDCert dict74Exec word_84 cf_84 = true :=
  (List.all_eq_true.mp shard03_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_97 : checkLinearDCert dict74Exec word_97 cf_97 = true :=
  (List.all_eq_true.mp shard03_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_101 : checkLinearCFCert dict74Exec word_101 ms_101 cf_101 eqR_101 eqI_101 lbl_101 = true :=
  (List.all_eq_true.mp shard03_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_124 : checkLinearCFCert dict74Exec word_124 ms_124 cf_124 eqR_124 eqI_124 lbl_124 = true :=
  (List.all_eq_true.mp shard03_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_143 : checkLinearCFCert dict74Exec word_143 ms_143 cf_143 eqR_143 eqI_143 lbl_143 = true :=
  (List.all_eq_true.mp shard03_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_150 : checkLinearDCert dict74Exec word_150 cf_150 = true :=
  (List.all_eq_true.mp shard03_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_177 : checkLinearCFCert dict74Exec word_177 ms_177 cf_177 eqR_177 eqI_177 lbl_177 = true :=
  (List.all_eq_true.mp shard03_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_186 : checkLinearCFCert dict74Exec word_186 ms_186 cf_186 eqR_186 eqI_186 lbl_186 = true :=
  (List.all_eq_true.mp shard03_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_206 : checkLinearCMCert dict74Exec word_206 ms_206 cf_206 eqR_206 eqI_206 lbl_206 = true :=
  (List.all_eq_true.mp shard03_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_207 : checkLinearDCert dict74Exec word_207 cf_207 = true :=
  (List.all_eq_true.mp shard03_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_234 : checkLinearCFCert dict74Exec word_234 ms_234 cf_234 eqR_234 eqI_234 lbl_234 = true :=
  (List.all_eq_true.mp shard03_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_241 : checkLinearCFCert dict74Exec word_241 ms_241 cf_241 eqR_241 eqI_241 lbl_241 = true :=
  (List.all_eq_true.mp shard03_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_244 : checkLinearCFCert dict74Exec word_244 ms_244 cf_244 eqR_244 eqI_244 lbl_244 = true :=
  (List.all_eq_true.mp shard03_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_251 : checkLinearCFCert dict74Exec word_251 ms_251 cf_251 eqR_251 eqI_251 lbl_251 = true :=
  (List.all_eq_true.mp shard03_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_272 : checkLinearDCert dict74Exec word_272 cf_272 = true :=
  (List.all_eq_true.mp shard03_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_277 : checkLinearCFCert dict74Exec word_277 ms_277 cf_277 eqR_277 eqI_277 lbl_277 = true :=
  (List.all_eq_true.mp shard03_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_297 : checkLinearCFCert dict74Exec word_297 ms_297 cf_297 eqR_297 eqI_297 lbl_297 = true :=
  (List.all_eq_true.mp shard03_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_307 : checkLinearCFCert dict74Exec word_307 ms_307 cf_307 eqR_307 eqI_307 lbl_307 = true :=
  (List.all_eq_true.mp shard03_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_342 : checkLinearCMCert dict74Exec word_342 ms_342 cf_342 eqR_342 eqI_342 lbl_342 = true :=
  (List.all_eq_true.mp shard03_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_362 : checkLinearDCert dict74Exec word_362 cf_362 = true :=
  (List.all_eq_true.mp shard03_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_365 : checkLinearCFCert dict74Exec word_365 ms_365 cf_365 eqR_365 eqI_365 lbl_365 = true :=
  (List.all_eq_true.mp shard03_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_376 : checkLinearCFCert dict74Exec word_376 ms_376 cf_376 eqR_376 eqI_376 lbl_376 = true :=
  (List.all_eq_true.mp shard03_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_386 : checkLinearDCert dict74Exec word_386 cf_386 = true :=
  (List.all_eq_true.mp shard03_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_400 : checkLinearDCert dict74Exec word_400 cf_400 = true :=
  (List.all_eq_true.mp shard03_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_415 : checkLinearDCert dict74Exec word_415 cf_415 = true :=
  (List.all_eq_true.mp shard03_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_422 : checkLinearDCert dict74Exec word_422 cf_422 = true :=
  (List.all_eq_true.mp shard03_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_424 : checkLinearDCert dict74Exec word_424 cf_424 = true :=
  (List.all_eq_true.mp shard03_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_444 : checkLinearCFCert dict74Exec word_444 ms_444 cf_444 eqR_444 eqI_444 lbl_444 = true :=
  (List.all_eq_true.mp shard03_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_454 : checkLinearCFCert dict74Exec word_454 ms_454 cf_454 eqR_454 eqI_454 lbl_454 = true :=
  (List.all_eq_true.mp shard03_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_464 : checkLinearCFCert dict74Exec word_464 ms_464 cf_464 eqR_464 eqI_464 lbl_464 = true :=
  (List.all_eq_true.mp shard03_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_475 : checkLinearCFCert dict74Exec word_475 ms_475 cf_475 eqR_475 eqI_475 lbl_475 = true :=
  (List.all_eq_true.mp shard03_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_491 : checkLinearDCert dict74Exec word_491 cf_491 = true :=
  (List.all_eq_true.mp shard03_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_495 : checkLinearDCert dict74Exec word_495 cf_495 = true :=
  (List.all_eq_true.mp shard03_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_527 : checkLinearCFCert dict74Exec word_527 ms_527 cf_527 eqR_527 eqI_527 lbl_527 = true :=
  (List.all_eq_true.mp shard03_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_532 : checkLinearCFCert dict74Exec word_532 ms_532 cf_532 eqR_532 eqI_532 lbl_532 = true :=
  (List.all_eq_true.mp shard03_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_544 : checkLinearCMCert dict74Exec word_544 ms_544 cf_544 eqR_544 eqI_544 lbl_544 = true :=
  (List.all_eq_true.mp shard03_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_546 : checkLinearCFCert dict74Exec word_546 ms_546 cf_546 eqR_546 eqI_546 lbl_546 = true :=
  (List.all_eq_true.mp shard03_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_584 : checkLinearCFCert dict74Exec word_584 ms_584 cf_584 eqR_584 eqI_584 lbl_584 = true :=
  (List.all_eq_true.mp shard03_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_597 : checkLinearDCert dict74Exec word_597 cf_597 = true :=
  (List.all_eq_true.mp shard03_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_615 : checkLinearDCert dict74Exec word_615 cf_615 = true :=
  (List.all_eq_true.mp shard03_all_ok) 47 (List.mem_range.mpr (by decide))
theorem cert_623 : checkLinearDCert dict74Exec word_623 cf_623 = true :=
  (List.all_eq_true.mp shard03_all_ok) 48 (List.mem_range.mpr (by decide))

end FastTangleCerts586
