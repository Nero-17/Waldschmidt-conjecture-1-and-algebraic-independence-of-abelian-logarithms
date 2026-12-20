import Q484.HeightFull.RankStopSectionTorsion
import Q484.Height.MarkedKummer
namespace Q484.Height
open ComplexFactor MarkedProjection Q484.HeightFull
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionTorsionActual {N : ℕ} [NeZero N] (D : SigmaExtension A L)
    (V : D.model.Coordinates ι u Λ η)
    (φ : H →+ A) (π : I → U →+ H) (mark : ∀ i : I, upperMarks i → H)
    {Tor : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (Tor i j)]
    (πT : ∀ i j, Tor i j →+ H) (κ : ∀ i j, (πT i j).ker ≃+ Additive Lˣ)
    (S : ∀ i j, H → Tor i j) (hs : ∀ i j b, πT i j (S i j b) = b)
    (liftT : ∀ i j, U →+ Tor i j)
    (projT : ∀ i j x, πT i j (liftT i j x) = π i x)
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i j)))
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (old : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x i, π i (old.symm x).val = (β.symm (x.1 i)).val)
    (col : ∀ x, (old x).1 = 0 → ∀ i j, liftT i j x.val =
      ((κ i j).symm (root ((old x).2 ⟨(i,j.val),j.property⟩)).val).val)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (inj : Function.Injective ι)
    (q : ∀ i, upperMarks i → ℂ) (hp : ∀ i j, ι (φ (mark i j)) = u (q i j))
    (a : ∀ i, upperMarks i → A) (ha : ∀ i j, ι (a i j) = u (q i j / N)) :
    let lift := fun i j => (D.sectionLift (φ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ (hμ i j)).comp (liftT i j)
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
      (∀ x i, π i (basis.symm x).val = (β.symm (x.1 i)).val) ∧
      (∀ x, (basis x).1 = 0 → ∀ i j, lift i j x.val =
        D.model.j (φ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val) ∧
      (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        V.value (φ (mark i j)) (lift i j (basis.symm x).val) (Λ v / N) (q i j) =
          Complex.exp (-(η v * (q i j / N)) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
            (2 * Real.pi * Complex.I / N))) ∧
      (∀ i j, q i j = N • (q i j / N)) := by
  intro lift
  have div (i) (j : upperMarks i) : q i j = N • (q i j / N) := by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  have hN (i) (j : upperMarks i) : N • a i j = φ (mark i j) := by
    apply inj
    rw [map_nsmul,ha,hp,← map_nsmul,← div]
  have hc (x) (hx : (old x).1 = 0) (i) (j : upperMarks i) : lift i j x.val =
      D.model.j (φ (mark i j)) (root ((old x).2 ⟨(i,j.val),j.property⟩)).val := by
    unfold lift
    rw [AddMonoidHom.comp_apply,col x hx,D.sectionLift_kernel,AddEquiv.apply_symm_apply]
    rfl
  let l (j : PairIndex I) : upperMarks j.val.1 := ⟨j.val.2,j.property⟩
  obtain ⟨basis,hr,hk,ht⟩ := rankStopSectionTorsion N D.model
    (fun j : PairIndex I => φ (mark _ (l j))) φ π (fun j => lift _ (l j))
    (fun j => rankStopSectionLift D _ _ _ _ _ _ (hμ _ (l j)) _ _ (projT _ (l j)))
    β root old row (fun x hx j => hc x hx _ (l j)) V hβ hroot
    (fun j => a _ (l j)) (fun j => q _ (l j) / N) (fun j => q _ (l j))
    (fun j => hN _ (l j)) (fun j => ha _ (l j)) (fun j => div _ (l j))
  exact ⟨basis,hr,fun x hx i j => hk x hx ⟨(i,j.val),j.property⟩,
    fun i j x => ht x ⟨(i,j.val),j.property⟩,div⟩
#print axioms rankStopSectionTorsionActual
end Q484.Height
