import Q484.Height.Restriction
import Q484.Height.PairGrid

namespace Q484.Height
variable {I J G F K L : Type} [LinearOrder I] [LinearOrder J] [Fintype J] [Nonempty J]
    [Field K] [Field F] [Field L] [Algebra K L] [Algebra F L]

/-- Any pivot can be chosen. The coefficient field contains the logarithms
of all original points, including the pivot. -/
theorem rankFineRestriction (P : I → G) (η : G → G → F) (ω : G → F)
    (hs : ∀ x y, η x y = η y x)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (ω (P i)))
      (fun z : PairIndex I => algebraMap F L (η (P z.val.1) (P z.val.2)))))
    (e : Option J ≃ I) :
    let Q := fun i => P (e i)
    let t := fun i => ω (Q (some i)) / ω (Q none)
    let M := Matrix.of fun i j => algebraMap F L
      (η (Q (some i)) (Q (some j)) - t i * η (Q none) (Q (some j)) -
        t j * η (Q (some i)) (Q none) + t i * t j * η (Q none) (Q none))
    let D := IntermediateField.adjoin K (Set.range fun i => algebraMap F L (ω (P i)))
    ω (Q none) ≠ 0 ∧
    AlgebraicIndependent D (fun z : PairIndex J => M z.val.1 z.val.2) ∧
    Transcendental D M.det := by
  intro Q t M D
  let q := fun i => algebraMap F L (ω (Q i))
  let h : Sym2 (Option J) → L := Sym2.lift
    ⟨fun i j => algebraMap F L (η (Q i) (Q j)),fun _ _ => congrArg _ (hs _ _)⟩
  let φ := (pairIndexEquiv I).symm ∘ Sym2.map e
  have hφ : Function.Injective φ :=
    (pairIndexEquiv I).symm.injective.comp (Sym2.map.injective e.injective)
  have joint : AlgebraicIndependent K (Sum.elim q h) := by
    have hinj : Function.Injective (Sum.map e φ) := by
      rintro (i|i) (j|j) he <;> simp [hφ.eq_iff] at he ⊢ <;> exact he
    convert hi.comp _ hinj using 1
    funext z
    cases z with
    | inl i => rfl
    | inr z =>
      induction z using Sym2.inductionOn with
      | _ i j =>
        have he : s((φ s(i,j)).val.1,(φ s(i,j)).val.2) = s(e i,e j) :=
          (pairIndexEquiv I).apply_symm_apply _
        change algebraMap F L (η (P (e i)) (P (e j))) =
          algebraMap F L (η (P (φ s(i,j)).val.1) (P (φ s(i,j)).val.2))
        rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · rw [ha,hb]
        · rw [ha,hb,hs]
  have hn : ω (Q none) ≠ 0 := by
    have ht : Transcendental K (algebraMap F L (ω (Q none))) := joint.transcendental (.inl none)
    intro hz
    rw [hz,map_zero] at ht
    exact ht (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  have hD : D = IntermediateField.adjoin K (Set.range q) := by
    unfold D
    congr 1
    exact (e.surjective.range_comp (fun i => algebraMap F L (ω (P i)))).symm
  have hm : M = Matrix.of (restrictedHeight q h) := by
    ext i j
    simp only [M, Matrix.of_apply,t,restrictedHeight,q,map_sub,map_mul,map_add,map_div₀]
    rfl
  rw [hD,hm]
  refine ⟨hn,?_,restricted_transcendental joint⟩
  obtain ⟨x,hx,he⟩ := restricted_independent joint
  convert hx.comp _ (pairIndexEquiv J).injective using 1
  funext z
  exact (he z.val.1 z.val.2).symm

#print axioms rankFineRestriction
end Q484.Height
