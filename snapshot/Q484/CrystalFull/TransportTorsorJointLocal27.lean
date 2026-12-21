import Q484.CrystalFull.TransportTorsorJointReduction27
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing
set_option maxHeartbeats 3000000
theorem firstJointLocal27 {O M K L : Type*} [CommRing O] [IsLocalRing O]
    [Field M] [Field K] [Field L] [Algebra O M] [Algebra (ResidueField O) K]
    (ι : K →+* L) (R S : Subalgebra O M) (X Y : K) (hY : ι Y ≠ 0)
    (f : R →+* Algebra.adjoin (ResidueField O) ({X,Y} : Set K))
    (g : S →+* Algebra.adjoin (ResidueField O) ({X/Y,Y⁻¹} : Set K))
    (x y : R) (t z : S) (ht : t.val = x.val / y.val) (hz : z.val = y.val⁻¹)
    (hc : ∀ u, ι (f (algebraMap O R u)).val = ι (algebraMap (ResidueField O) K (residue O u)))
    (hfx : ι (f x).val = ι X) (hfy : ι (f y).val = ι Y)
    (compat : ∀ (n : ℕ) (a : R) (b : S), a.val = y.val^n*b.val →
      ι (f a).val = (ι Y)^n*ι (g b).val) :
    Function.Surjective f ∧ Function.Surjective g ∧
    ι (g t).val = ι X / ι Y ∧ ι (g z).val = (ι Y)⁻¹ ∧
    (∀ u, ι (g (algebraMap O S u)).val = ι (algebraMap (ResidueField O) K (residue O u))) ∧
    RingHom.ker (ι.comp ((algebraMap (ResidueField O) K).comp (residue O))) =
      maximalIdeal O := by
  have yn : Y ≠ 0 := fun e => hY (by rw [e,map_zero])
  obtain ⟨sf,sg,gt,gz,gc⟩ := firstJointReduction27 (residue O) residue_surjective
    R S X Y yn f g x y t z ht hz (fun u => ι.injective (hc u))
    (ι.injective hfx) (ι.injective hfy) (by
      intro n a b hab
      apply ι.injective
      rw [map_mul,map_pow]
      exact compat n a b hab)
  refine ⟨sf,sg,by rw [gt,map_div₀],by rw [gz,map_inv₀],fun u => congrArg ι (gc u),?_⟩
  ext u
  change ι (algebraMap (ResidueField O) K (residue O u)) = 0 ↔ u ∈ maximalIdeal O
  have h : ι (algebraMap (ResidueField O) K (residue O u)) = 0 ↔ residue O u = 0 := by
    constructor
    · intro e
      apply (algebraMap (ResidueField O) K).injective
      apply ι.injective
      rw [e,map_zero,map_zero]
    · intro e
      rw [e,map_zero,map_zero]
  rw [h]
  exact Ideal.Quotient.eq_zero_iff_mem

#print axioms firstJointLocal27
end Q484.Crystal.NeroFirstCopy
