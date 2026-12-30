namespace QSym.PSIProof
open PSI RankedRows Distribution
noncomputable section
variable {α β : Type}
theorem resume {d : Checked α} {k : α → Checked β} {x : α} {r : C β}
    (h : d.run = point x) (hk : (k x).run = r) :
    (sampleChecked d k).run = r :=
  Eq.trans (congrArg (fun c => seqC c (fun a => (k a).run)) h)
    (Eq.trans (seq_point x (fun a => (k a).run)) hk)
theorem showPoint {d : Checked α} {x : α} (h : d.run = point x) :
    (successes d).run = some (.dirac x) :=
  congrArg (fun c => bindValue c (some some)) h

theorem stopChecked {d : Checked α} {k : α → Checked β}
    (h : d.run = RankedRows.fault) :
    (sampleChecked d k).run = RankedRows.fault :=
  Eq.trans (congrArg (fun c => seqC c (fun a => (k a).run)) h)
    (seq_fault (fun a => (k a).run))

theorem showNoError {d : C α} {x : α} (h : d = point x) : errorPr d = some 0 :=
  Eq.trans (congrArg errorPr h) (point_error (c := point x) (x := x) rfl)
