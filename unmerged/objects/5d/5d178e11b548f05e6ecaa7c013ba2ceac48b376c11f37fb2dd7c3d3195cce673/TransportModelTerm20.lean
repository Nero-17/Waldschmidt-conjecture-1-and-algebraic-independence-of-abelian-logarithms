import Mathlib
namespace Q484.CrystalFull
noncomputable section
open scoped Classical
universe u
variable {R : Type u} [CommRing R] {I : Ideal R} (g : DividedPowers I)
    (B : Type u) [CommRing B] [Algebra R B]
structure PDTest20 where
  S : Type u
  [ring : CommRing S]
  [alg : Algebra R S]
  M : Ideal S
  d : DividedPowers M
  base : g.IsDPMorphism d (algebraMap R S)
  l : B →ₐ[R] S
  q : B →ₐ[R] S
  agree : ∀ x, l x - q x ∈ M
attribute [instance] PDTest20.ring PDTest20.alg

inductive PDTerm20 (C : Type u) : Type u
  | left (x : C)
  | right (x : C)
  | add (x y : PDTerm20 C)
  | mul (x y : PDTerm20 C)
  | gamma (n : ℕ) (x : PDTerm20 C)

abbrev PDProduct20 := ∀ m : PDTest20 g B, m.S

def PDTerm20.value : PDTerm20 B → PDProduct20 g B
  | .left x => fun m => m.l x
  | .right x => fun m => m.q x
  | .add x y => value x + value y
  | .mul x y => value x * value y
  | .gamma n x =>
    if ∀ m : PDTest20 g B, value x m ∈ m.M then
      fun m => m.d.dpow n (value x m)
    else 0

def pdModelLeft20 : B →ₐ[R] PDProduct20 g B where
  toFun x m := m.l x
  map_one' := funext fun m => map_one m.l
  map_mul' x y := funext fun m => map_mul m.l x y
  map_zero' := funext fun m => map_zero m.l
  map_add' x y := funext fun m => map_add m.l x y
  commutes' r := funext fun m => m.l.commutes r

def pdModelRight20 : B →ₐ[R] PDProduct20 g B where
  toFun x m := m.q x
  map_one' := funext fun m => map_one m.q
  map_mul' x y := funext fun m => map_mul m.q x y
  map_zero' := funext fun m => map_zero m.q
  map_add' x y := funext fun m => map_add m.q x y
  commutes' r := funext fun m => m.q.commutes r

def pdModelEval20 (m : PDTest20 g B) : PDProduct20 g B →ₐ[R] m.S where
  toFun z := z m
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
#print axioms PDTerm20.value
#print axioms pdModelEval20
end
end Q484.CrystalFull
