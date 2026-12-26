namespace QSym.PSI
noncomputable section
open scoped Classical

private theorem applyTotal {α β : Type} (f : Function1 α β) (x : α) (h : f.domain x) :
    f.apply (some x) = some (f.value x) :=
  (if_pos h : (if f.domain x then some (f.value x) else none) = some (f.value x))

private theorem applyTotal₂ {α β γ : Type} (f : Function2 α β γ) (x : α) (y : β) (h : f.domain x y) :
    f.apply (some x) (some y) = some (f.value x y) :=
  (if_pos h : (if f.domain x y then some (f.value x y) else none) = some (f.value x y))

private theorem naturalOffset (lo : Option ℤ) (i : ℕ) :
    addN (naturalPosition lo) (some i) = lo.map (fun z => z.toNat + i) :=
  match lo with
  | none => rfl
  | some z =>
    let h : naturalPosition (some z) = some z.toNat :=
      (congrArg (fun x => Functions.floorN.apply (toReal x))
        (applyTotal Functions.castZQ z trivial)).trans
      ((congrArg Functions.floorN.apply (applyTotal Functions.castQR (z : ℚ) trivial)).trans
      ((applyTotal Functions.floorN ((z : ℚ) : ℝ) trivial).trans
        (congrArg some ((Int.floor_toNat ((z : ℚ) : ℝ)).symm.trans
          (congrArg Int.toNat ((congrArg Int.floor (Rat.cast_intCast (α := ℝ) z)).trans
            (Int.floor_intCast z)))))))
    (congrArg (fun x => addN x (some i)) h).trans (applyTotal₂ Functions.addN z.toNat i trivial)

/-- A fixed slice with a known integer start can project the original
    entries directly. Guard the two bounds before using any projection. -/
private def checkedProjections (n : ℕ) (xs : Option (Row α)) (lo hi : Option ℤ)
    (atIndex : ℕ → Option ℕ) : Checked (Fields n α) :=
  halfOpen (toInt (rowLength xs)) lo hi fun _ _ =>
    ok (fields n ((List.range n).map fun i => readEntry xs (atIndex i))
      ((List.length_map _).trans List.length_range))

def checkedLiteralSlice (n : ℕ) (xs : Option (Row α)) (lo hi : Option ℤ) : Checked (Fields n α) :=
  checkedProjections n xs lo hi fun i => lo.map (fun z => z.toNat + i)

theorem checkedLiteralSlice_eq (n : ℕ) (xs : Option (Row α)) (lo hi : Option ℤ) :
    checkedFieldsSlice n xs lo hi = checkedLiteralSlice n xs lo hi :=
  congrArg (checkedProjections n xs lo hi) (funext (naturalOffset lo))
#qsym_check_axioms checkedLiteralSlice_eq

end
end QSym.PSI
