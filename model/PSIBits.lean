
/- Signed bit operations use an infinite two's complement representation.
   Arithmetic shift discards the low bit. Once each input is all sign
   bits the answer is the sign extension of the combined bit. -/
namespace QSym.PSI
noncomputable section

def complementZ (x : Option ℤ) := subZ (negZ x) (some 1)

def combineBits (op : Option Bool → Option Bool → Option Bool)
    (x y : Option ℤ) : Option ℤ :=
  let shift (a : Option ℤ) := Functions.floorR.apply (toReal (divQ (toRat a) (some 2)))
  let sign (a : Option ℤ) := Value.not (nonzeroZ (subZ a (some (-1))))
  let constant (a : Option ℤ) := Value.or (Value.not (nonzeroZ a)) (sign a)
  let low (a : Option ℤ) := Value.not (nonzeroZ (subZ (subZ a (mulZ (some 2) (shift a))) (some 1)))
  let combine := fun b c => Value.mask (op b c) (some (1 : ℤ))
  let pair (a b : Option ℤ) := Tensor.consValue a (Tensor.consValue b Tensor.nilValue)
  let loop := Recursion.fixedValue (some fun again : Fields 2 ℤ → Option ℤ =>
    some fun p =>
      let a := Tensor.getValue (some p) (some 0)
      let b := Tensor.getValue (some p) (some 1)
      let done := Value.and (constant a) (constant b)
      let rest := (pair (shift a) (shift b)).bind again
      addZ (Value.mask done (negZ (combine (sign a) (sign b))))
        (Value.mask (Value.not done) (addZ (combine (low a) (low b)) (mulZ (some 2) rest))))
  loop.bind fun f => (pair x y).bind f

def bitAndZ := combineBits Value.and
def bitOrZ := combineBits Value.or
def bitXorZ := combineBits (fun a b => Value.not (Functions.eqB.apply a b))

end
end QSym.PSI
