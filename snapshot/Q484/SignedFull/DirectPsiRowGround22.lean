import Q484.SignedFull.DirectPsiRowCost
import Q484.SignedFull.DirectPsiRowPrimes
import Q484.CrystalFull.JetHeightField

namespace Q484.Signed.Direct
open NumberField IsDedekindDomain Q484.Local Q484.Smooth Q484.Division Q484.CompareFull
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Readout
open scoped NumberField Classical

theorem psiRowGround22 {I L₀ : Type} [Fintype I] [Field L₀] [NumberField L₀]
    (z : I → L₀) :
    ∃ Z L R : ℝ, 1 ≤ L ∧ 1 ≤ R ∧
      (∀ (F : Type) [Field F] [NumberField F] (j : L₀ →+* F),
        jointEnvelope (K:=F) (fun a => ∃ i, j (z i) = a) Z ∧
        ∀ (v : InfinitePlace F) i, ‖v.embedding (j (z i))‖ ≤ L) ∧
      ∀ (Base F : Type) [Field Base] [NumberField Base] [Field F] [NumberField F]
        [Algebra Base F] (j : L₀ →+* F) (q : ℕ) [Fact q.Prime]
        (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
        (v : ↥(receivingPlaces F place)),
        let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
        ∀ i, ‖σ (j (z i))‖ ≤ R := by
  obtain ⟨D,hd,hz⟩ := jetField_clear z
  obtain ⟨T,hT⟩ := (Set.finite_range (fun a : (L₀ →+* ℂ) × I => ‖a.1 (z a.2)‖)).bddAbove
  have clear {F : Type} [Field F] [NumberField F] (j : L₀ →+* F) (i : I) :
      IdealClears (Ideal.span {(D : 𝓞 F)}) (j (z i)) := by
    apply idealClears_natCast
    rw [← map_natCast j, ← map_mul]
    exact IsIntegral.map j.toIntAlgHom (show IsIntegral ℤ ((D:L₀) * z i) from hz i)
  refine ⟨Real.log D + Real.log (max 1 T), max 1 T, D, le_max_left _ _,
    Nat.one_le_cast.mpr hd, ?_, ?_⟩
  · intro F _ _ j
    constructor
    · refine principal_joint_envelope _ D hd.ne' T ?_ ?_
      · rintro _ ⟨i,rfl⟩
        exact clear j i
      · rintro _ ⟨i,rfl⟩ σ
        exact hT ⟨(σ.comp j,i),rfl⟩
    · intro v i
      exact le_max_of_le_right (hT ⟨(v.embedding.comp j,i),rfl⟩)
  · intro Base F _ _ _ _ _ j q _ place _ _ v σ i
    apply naturalClearReceive q σ hd
    exact clear j i

#print axioms psiRowGround22
end Q484.Signed.Direct
