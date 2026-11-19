import FastTangleData586

/-! # FastTangleCertShard10: Consolidated Parallel Shard Certificate (48 Configurations) -/

namespace FastTangleCerts586
open FastTangleExec FastTangleData586

def checkShard10 (i : Nat) : Bool :=
  if i < 24 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            checkLinearDCert dict74Exec word_9 cf_9
          else
            if i < 2 then
              checkLinearCMCert dict74Exec word_38 ms_38 cf_38 eqR_38 eqI_38 lbl_38
            else
              checkLinearCFCert dict74Exec word_41 ms_41 cf_41 eqR_41 eqI_41 lbl_41
        else
          if i < 4 then
            checkLinearDCert dict74Exec word_67 cf_67
          else
            if i < 5 then
              checkLinearCFCert dict74Exec word_73 ms_73 cf_73 eqR_73 eqI_73 lbl_73
            else
              checkWheelDCert cf_104
      else
        if i < 9 then
          if i < 7 then
            checkLinearDCert dict74Exec word_112 cf_112
          else
            if i < 8 then
              checkLinearDCert dict74Exec word_117 cf_117
            else
              checkLinearCFCert dict74Exec word_130 ms_130 cf_130 eqR_130 eqI_130 lbl_130
        else
          if i < 10 then
            checkLinearCFCert dict74Exec word_136 ms_136 cf_136 eqR_136 eqI_136 lbl_136
          else
            if i < 11 then
              checkLinearCFCert dict74Exec word_158 ms_158 cf_158 eqR_158 eqI_158 lbl_158
            else
              checkLinearCFCert dict74Exec word_160 ms_160 cf_160 eqR_160 eqI_160 lbl_160
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            checkLinearCFCert dict74Exec word_164 ms_164 cf_164 eqR_164 eqI_164 lbl_164
          else
            if i < 14 then
              checkLinearDCert dict74Exec word_174 cf_174
            else
              checkLinearCFCert dict74Exec word_193 ms_193 cf_193 eqR_193 eqI_193 lbl_193
        else
          if i < 16 then
            checkLinearCFCert dict74Exec word_196 ms_196 cf_196 eqR_196 eqI_196 lbl_196
          else
            if i < 17 then
              checkLinearDCert dict74Exec word_222 cf_222
            else
              checkLinearCFCert dict74Exec word_227 ms_227 cf_227 eqR_227 eqI_227 lbl_227
      else
        if i < 21 then
          if i < 19 then
            checkLinearCFCert dict74Exec word_259 ms_259 cf_259 eqR_259 eqI_259 lbl_259
          else
            if i < 20 then
              checkLinearCFCert dict74Exec word_262 ms_262 cf_262 eqR_262 eqI_262 lbl_262
            else
              checkLinearCMCert dict74Exec word_287 ms_287 cf_287 eqR_287 eqI_287 lbl_287
        else
          if i < 22 then
            checkLinearCFCert dict74Exec word_290 ms_290 cf_290 eqR_290 eqI_290 lbl_290
          else
            if i < 23 then
              checkLinearCFCert dict74Exec word_314 ms_314 cf_314 eqR_314 eqI_314 lbl_314
            else
              checkLinearCFCert dict74Exec word_319 ms_319 cf_319 eqR_319 eqI_319 lbl_319
  else
    if i < 36 then
      if i < 30 then
        if i < 27 then
          if i < 25 then
            checkLinearDCert dict74Exec word_325 cf_325
          else
            if i < 26 then
              checkLinearCFCert dict74Exec word_335 ms_335 cf_335 eqR_335 eqI_335 lbl_335
            else
              checkLinearCFCert dict74Exec word_338 ms_338 cf_338 eqR_338 eqI_338 lbl_338
        else
          if i < 28 then
            checkLinearCFCert dict74Exec word_353 ms_353 cf_353 eqR_353 eqI_353 lbl_353
          else
            if i < 29 then
              checkLinearCFCert dict74Exec word_357 ms_357 cf_357 eqR_357 eqI_357 lbl_357
            else
              checkLinearDCert dict74Exec word_385 cf_385
      else
        if i < 33 then
          if i < 31 then
            checkLinearCFCert dict74Exec word_396 ms_396 cf_396 eqR_396 eqI_396 lbl_396
          else
            if i < 32 then
              checkLinearDCert dict74Exec word_405 cf_405
            else
              checkLinearDCert dict74Exec word_408 cf_408
        else
          if i < 34 then
            checkLinearCFCert dict74Exec word_432 ms_432 cf_432 eqR_432 eqI_432 lbl_432
          else
            if i < 35 then
              checkLinearCFCert dict74Exec word_441 ms_441 cf_441 eqR_441 eqI_441 lbl_441
            else
              checkLinearCFCert dict74Exec word_463 ms_463 cf_463 eqR_463 eqI_463 lbl_463
    else
      if i < 42 then
        if i < 39 then
          if i < 37 then
            checkLinearCFCert dict74Exec word_467 ms_467 cf_467 eqR_467 eqI_467 lbl_467
          else
            if i < 38 then
              checkLinearCFCert dict74Exec word_502 ms_502 cf_502 eqR_502 eqI_502 lbl_502
            else
              checkLinearCFCert dict74Exec word_506 ms_506 cf_506 eqR_506 eqI_506 lbl_506
        else
          if i < 40 then
            checkLinearCFCert dict74Exec word_523 ms_523 cf_523 eqR_523 eqI_523 lbl_523
          else
            if i < 41 then
              checkLinearDCert dict74Exec word_526 cf_526
            else
              checkLinearCFCert dict74Exec word_562 ms_562 cf_562 eqR_562 eqI_562 lbl_562
      else
        if i < 45 then
          if i < 43 then
            checkLinearCMCert dict74Exec word_574 ms_574 cf_574 eqR_574 eqI_574 lbl_574
          else
            if i < 44 then
              checkLinearDCert dict74Exec word_577 cf_577
            else
              checkLinearDCert dict74Exec word_582 cf_582
        else
          if i < 46 then
            checkLinearDCert dict74Exec word_594 cf_594
          else
            if i < 47 then
              checkLinearCFCert dict74Exec word_601 ms_601 cf_601 eqR_601 eqI_601 lbl_601
            else
              checkLinearCMCert dict74Exec word_612 ms_612 cf_612 eqR_612 eqI_612 lbl_612

theorem shard10_all_ok : (List.range 48).all checkShard10 = true := by
  native_decide

theorem cert_9 : checkLinearDCert dict74Exec word_9 cf_9 = true :=
  (List.all_eq_true.mp shard10_all_ok) 0 (List.mem_range.mpr (by decide))
theorem cert_38 : checkLinearCMCert dict74Exec word_38 ms_38 cf_38 eqR_38 eqI_38 lbl_38 = true :=
  (List.all_eq_true.mp shard10_all_ok) 1 (List.mem_range.mpr (by decide))
theorem cert_41 : checkLinearCFCert dict74Exec word_41 ms_41 cf_41 eqR_41 eqI_41 lbl_41 = true :=
  (List.all_eq_true.mp shard10_all_ok) 2 (List.mem_range.mpr (by decide))
theorem cert_67 : checkLinearDCert dict74Exec word_67 cf_67 = true :=
  (List.all_eq_true.mp shard10_all_ok) 3 (List.mem_range.mpr (by decide))
theorem cert_73 : checkLinearCFCert dict74Exec word_73 ms_73 cf_73 eqR_73 eqI_73 lbl_73 = true :=
  (List.all_eq_true.mp shard10_all_ok) 4 (List.mem_range.mpr (by decide))
theorem cert_104 : checkWheelDCert cf_104 = true :=
  (List.all_eq_true.mp shard10_all_ok) 5 (List.mem_range.mpr (by decide))
theorem cert_112 : checkLinearDCert dict74Exec word_112 cf_112 = true :=
  (List.all_eq_true.mp shard10_all_ok) 6 (List.mem_range.mpr (by decide))
theorem cert_117 : checkLinearDCert dict74Exec word_117 cf_117 = true :=
  (List.all_eq_true.mp shard10_all_ok) 7 (List.mem_range.mpr (by decide))
theorem cert_130 : checkLinearCFCert dict74Exec word_130 ms_130 cf_130 eqR_130 eqI_130 lbl_130 = true :=
  (List.all_eq_true.mp shard10_all_ok) 8 (List.mem_range.mpr (by decide))
theorem cert_136 : checkLinearCFCert dict74Exec word_136 ms_136 cf_136 eqR_136 eqI_136 lbl_136 = true :=
  (List.all_eq_true.mp shard10_all_ok) 9 (List.mem_range.mpr (by decide))
theorem cert_158 : checkLinearCFCert dict74Exec word_158 ms_158 cf_158 eqR_158 eqI_158 lbl_158 = true :=
  (List.all_eq_true.mp shard10_all_ok) 10 (List.mem_range.mpr (by decide))
theorem cert_160 : checkLinearCFCert dict74Exec word_160 ms_160 cf_160 eqR_160 eqI_160 lbl_160 = true :=
  (List.all_eq_true.mp shard10_all_ok) 11 (List.mem_range.mpr (by decide))
theorem cert_164 : checkLinearCFCert dict74Exec word_164 ms_164 cf_164 eqR_164 eqI_164 lbl_164 = true :=
  (List.all_eq_true.mp shard10_all_ok) 12 (List.mem_range.mpr (by decide))
theorem cert_174 : checkLinearDCert dict74Exec word_174 cf_174 = true :=
  (List.all_eq_true.mp shard10_all_ok) 13 (List.mem_range.mpr (by decide))
theorem cert_193 : checkLinearCFCert dict74Exec word_193 ms_193 cf_193 eqR_193 eqI_193 lbl_193 = true :=
  (List.all_eq_true.mp shard10_all_ok) 14 (List.mem_range.mpr (by decide))
theorem cert_196 : checkLinearCFCert dict74Exec word_196 ms_196 cf_196 eqR_196 eqI_196 lbl_196 = true :=
  (List.all_eq_true.mp shard10_all_ok) 15 (List.mem_range.mpr (by decide))
theorem cert_222 : checkLinearDCert dict74Exec word_222 cf_222 = true :=
  (List.all_eq_true.mp shard10_all_ok) 16 (List.mem_range.mpr (by decide))
theorem cert_227 : checkLinearCFCert dict74Exec word_227 ms_227 cf_227 eqR_227 eqI_227 lbl_227 = true :=
  (List.all_eq_true.mp shard10_all_ok) 17 (List.mem_range.mpr (by decide))
theorem cert_259 : checkLinearCFCert dict74Exec word_259 ms_259 cf_259 eqR_259 eqI_259 lbl_259 = true :=
  (List.all_eq_true.mp shard10_all_ok) 18 (List.mem_range.mpr (by decide))
theorem cert_262 : checkLinearCFCert dict74Exec word_262 ms_262 cf_262 eqR_262 eqI_262 lbl_262 = true :=
  (List.all_eq_true.mp shard10_all_ok) 19 (List.mem_range.mpr (by decide))
theorem cert_287 : checkLinearCMCert dict74Exec word_287 ms_287 cf_287 eqR_287 eqI_287 lbl_287 = true :=
  (List.all_eq_true.mp shard10_all_ok) 20 (List.mem_range.mpr (by decide))
theorem cert_290 : checkLinearCFCert dict74Exec word_290 ms_290 cf_290 eqR_290 eqI_290 lbl_290 = true :=
  (List.all_eq_true.mp shard10_all_ok) 21 (List.mem_range.mpr (by decide))
theorem cert_314 : checkLinearCFCert dict74Exec word_314 ms_314 cf_314 eqR_314 eqI_314 lbl_314 = true :=
  (List.all_eq_true.mp shard10_all_ok) 22 (List.mem_range.mpr (by decide))
theorem cert_319 : checkLinearCFCert dict74Exec word_319 ms_319 cf_319 eqR_319 eqI_319 lbl_319 = true :=
  (List.all_eq_true.mp shard10_all_ok) 23 (List.mem_range.mpr (by decide))
theorem cert_325 : checkLinearDCert dict74Exec word_325 cf_325 = true :=
  (List.all_eq_true.mp shard10_all_ok) 24 (List.mem_range.mpr (by decide))
theorem cert_335 : checkLinearCFCert dict74Exec word_335 ms_335 cf_335 eqR_335 eqI_335 lbl_335 = true :=
  (List.all_eq_true.mp shard10_all_ok) 25 (List.mem_range.mpr (by decide))
theorem cert_338 : checkLinearCFCert dict74Exec word_338 ms_338 cf_338 eqR_338 eqI_338 lbl_338 = true :=
  (List.all_eq_true.mp shard10_all_ok) 26 (List.mem_range.mpr (by decide))
theorem cert_353 : checkLinearCFCert dict74Exec word_353 ms_353 cf_353 eqR_353 eqI_353 lbl_353 = true :=
  (List.all_eq_true.mp shard10_all_ok) 27 (List.mem_range.mpr (by decide))
theorem cert_357 : checkLinearCFCert dict74Exec word_357 ms_357 cf_357 eqR_357 eqI_357 lbl_357 = true :=
  (List.all_eq_true.mp shard10_all_ok) 28 (List.mem_range.mpr (by decide))
theorem cert_385 : checkLinearDCert dict74Exec word_385 cf_385 = true :=
  (List.all_eq_true.mp shard10_all_ok) 29 (List.mem_range.mpr (by decide))
theorem cert_396 : checkLinearCFCert dict74Exec word_396 ms_396 cf_396 eqR_396 eqI_396 lbl_396 = true :=
  (List.all_eq_true.mp shard10_all_ok) 30 (List.mem_range.mpr (by decide))
theorem cert_405 : checkLinearDCert dict74Exec word_405 cf_405 = true :=
  (List.all_eq_true.mp shard10_all_ok) 31 (List.mem_range.mpr (by decide))
theorem cert_408 : checkLinearDCert dict74Exec word_408 cf_408 = true :=
  (List.all_eq_true.mp shard10_all_ok) 32 (List.mem_range.mpr (by decide))
theorem cert_432 : checkLinearCFCert dict74Exec word_432 ms_432 cf_432 eqR_432 eqI_432 lbl_432 = true :=
  (List.all_eq_true.mp shard10_all_ok) 33 (List.mem_range.mpr (by decide))
theorem cert_441 : checkLinearCFCert dict74Exec word_441 ms_441 cf_441 eqR_441 eqI_441 lbl_441 = true :=
  (List.all_eq_true.mp shard10_all_ok) 34 (List.mem_range.mpr (by decide))
theorem cert_463 : checkLinearCFCert dict74Exec word_463 ms_463 cf_463 eqR_463 eqI_463 lbl_463 = true :=
  (List.all_eq_true.mp shard10_all_ok) 35 (List.mem_range.mpr (by decide))
theorem cert_467 : checkLinearCFCert dict74Exec word_467 ms_467 cf_467 eqR_467 eqI_467 lbl_467 = true :=
  (List.all_eq_true.mp shard10_all_ok) 36 (List.mem_range.mpr (by decide))
theorem cert_502 : checkLinearCFCert dict74Exec word_502 ms_502 cf_502 eqR_502 eqI_502 lbl_502 = true :=
  (List.all_eq_true.mp shard10_all_ok) 37 (List.mem_range.mpr (by decide))
theorem cert_506 : checkLinearCFCert dict74Exec word_506 ms_506 cf_506 eqR_506 eqI_506 lbl_506 = true :=
  (List.all_eq_true.mp shard10_all_ok) 38 (List.mem_range.mpr (by decide))
theorem cert_523 : checkLinearCFCert dict74Exec word_523 ms_523 cf_523 eqR_523 eqI_523 lbl_523 = true :=
  (List.all_eq_true.mp shard10_all_ok) 39 (List.mem_range.mpr (by decide))
theorem cert_526 : checkLinearDCert dict74Exec word_526 cf_526 = true :=
  (List.all_eq_true.mp shard10_all_ok) 40 (List.mem_range.mpr (by decide))
theorem cert_562 : checkLinearCFCert dict74Exec word_562 ms_562 cf_562 eqR_562 eqI_562 lbl_562 = true :=
  (List.all_eq_true.mp shard10_all_ok) 41 (List.mem_range.mpr (by decide))
theorem cert_574 : checkLinearCMCert dict74Exec word_574 ms_574 cf_574 eqR_574 eqI_574 lbl_574 = true :=
  (List.all_eq_true.mp shard10_all_ok) 42 (List.mem_range.mpr (by decide))
theorem cert_577 : checkLinearDCert dict74Exec word_577 cf_577 = true :=
  (List.all_eq_true.mp shard10_all_ok) 43 (List.mem_range.mpr (by decide))
theorem cert_582 : checkLinearDCert dict74Exec word_582 cf_582 = true :=
  (List.all_eq_true.mp shard10_all_ok) 44 (List.mem_range.mpr (by decide))
theorem cert_594 : checkLinearDCert dict74Exec word_594 cf_594 = true :=
  (List.all_eq_true.mp shard10_all_ok) 45 (List.mem_range.mpr (by decide))
theorem cert_601 : checkLinearCFCert dict74Exec word_601 ms_601 cf_601 eqR_601 eqI_601 lbl_601 = true :=
  (List.all_eq_true.mp shard10_all_ok) 46 (List.mem_range.mpr (by decide))
theorem cert_612 : checkLinearCMCert dict74Exec word_612 ms_612 cf_612 eqR_612 eqI_612 lbl_612 = true :=
  (List.all_eq_true.mp shard10_all_ok) 47 (List.mem_range.mpr (by decide))

end FastTangleCerts586
