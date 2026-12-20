import Q484.HeightFull.RankFineRestrictionSpan
namespace Q484.Height
variable {I J G K L F W A : Type} [LinearOrder I] [LinearOrder J] [Fintype J] [Nonempty J]
    [Field K] [Field F] [Field L] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W] [CharZero F] [CharZero K] [CharZero L]
    [Algebra.IsAlgebraic ℚ K] [IsScalarTower ℚ K L]

theorem sampleColumns (P : I → G) (η : G → G → F) (ω : G → F)
    (hs : ∀ x y, η x y = η y x)
    (samples : A → F) (raw : AlgebraicIndependent ℚ samples)
    (sel : I ⊕ PairIndex I → A) (inj : Function.Injective sel)
    (values : Sum.elim (fun i => ω (P i)) (fun z : PairIndex I => η (P z.val.1) (P z.val.2)) = samples ∘ sel)
    (e : Option J ≃ I) (b : I → W) (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F)
    (hb : ∀ i j, B (b i) (b j) = η (P i) (P j)) (hf : ∀ i, f (b i) = ω (P i)) :
    let v := fun i => b (e (some i)) - (f (b (e (some i))) / f (b (e none))) • b (e none)
    let M := Matrix.of fun i j => algebraMap F L (B (v i) (v j))
    let D := IntermediateField.adjoin K (Set.range fun i => algebraMap F L (ω (P i)))
    f (b (e none)) ≠ 0 ∧ LinearIndependent F v ∧
    Submodule.span F (Set.range v) = Submodule.span F (Set.range b) ⊓ LinearMap.ker f ∧
    (∃ d : Module.Basis J F ↥(Submodule.span F (Set.range b) ⊓ LinearMap.ker f : Submodule F W),
      ∀ i, (d i).val = v i) ∧
    AlgebraicIndependent D (fun z : PairIndex J => M z.val.1 z.val.2) ∧
    Transcendental D M.det := by
  let emb : F →ₐ[ℚ] L := { algebraMap F L with commutes' := fun r => by simp }
  have hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (ω (P i)))
      (fun z : PairIndex I => algebraMap F L (η (P z.val.1) (P z.val.2)))) := by
    have extd := (raw.map' (f := emb) emb.injective).extendScalars K
    have h := extd.comp sel inj
    change AlgebraicIndependent K (emb ∘ (samples ∘ sel)) at h
    rw [← values] at h
    convert h using 1
    funext i
    cases i <;> rfl
  exact rankFineRestrictionSpan P η ω hs hi e b B f hb hf
#print axioms sampleColumns
end Q484.Height
