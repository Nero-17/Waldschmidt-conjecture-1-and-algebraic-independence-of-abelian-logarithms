import Q484.SingleCrystal.ChainDoubleRoots
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal
open scoped Classical
variable {I E H A C : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup H]
    [AddCommGroup A] [AddCommGroup C] {ι : A →+ C} {u : ℂ →+ C} {Λ : ℤ × ℤ →+ ℂ}

/-- Normalize all projected logarithms at once by a torsion translation over the given field. -/
theorem chainRootSeed (N : ℕ) [NeZero N] (φ : H →+ A) (π : I → E →+ H)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (old : killedBy N E ≃+ TorsionCoords I N)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm (v.1,v.2)).val) = u (Λ v / N))
    (row : ∀ x i, π i x.val = (β.symm ((old x).1 i)).val)
    (P Q : E) (hQ : N • Q = P) (z : I → ℂ)
    (onto : Function.Surjective u) (exactness : ∀ x, u x = 0 ↔ ∃ v, Λ v = x)
    (base : ∀ i, ι (φ (π i P)) = u (z i)) :
    ∃ seed : E, N • seed = P ∧ ∀ i, ι (φ (π i seed)) = u (z i / N) := by
  choose a ha using fun i => onto (ι (φ (π i Q)))
  have period (i : I) : ∃ v, Λ v = z i - N • a i := by
    apply (exactness _).mp
    rw [map_sub,map_nsmul,ha,← map_nsmul,← map_nsmul,← map_nsmul,hQ,base,sub_self]
  choose v hv using period
  let shift := old.symm ((fun i => (((v i).1 : ZMod N),((v i).2 : ZMod N))),0)
  refine ⟨Q + shift.val,by rw [smul_add,hQ,shift.property,add_zero],?_⟩
  intro i
  have hs : π i shift.val = (β.symm ((v i).1,(v i).2)).val := by
    rw [row]
    simp only [shift,old.apply_symm_apply]
  rw [map_add,hs,map_add,map_add,hβ,← ha,← map_add,hv,nsmul_eq_mul]
  congr 1
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  <;> ring

#print axioms chainRootSeed
end Q484.JointCrystal

