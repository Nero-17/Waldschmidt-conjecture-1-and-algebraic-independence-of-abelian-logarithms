import Q484.Curve.WeilEmbeddingData
import Q484.Geometry.MonHom

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "Emb" => (DescentField →ₐ[ℚ] Ω)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem tower1644Component {X Y I : Type*}
    (e : X ≃ (I → Additive Y)) (v : I → Y) (j : I) :
    (e (e.symm (fun i => Additive.ofMul (v i))) j).toMul = v j := by
  rw [Equiv.apply_symm_apply]
  rfl

theorem tower1631Represented (W E : AbelianVariety ℚ)
    (split : ∀ T : Over (Spec (.of Ω)), schemePoints (ambientBase W.variety Ω) T ≃+
      (Fin 5 → schemePoints (ambientBase E.variety Ω) T))
    (nat : ∀ (T U : Over (Spec (.of Ω))) (a : T ⟶ U) (x : schemePoints (ambientBase W.variety Ω) U)
      (j : Fin 5), (split T (Additive.ofMul (a ≫ x.toMul)) j).toMul =
        a ≫ (split U x j).toMul)
    (gal : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      let p := split (ambientBase W.variety Ω) (Additive.ofMul (𝟙 _))
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).toMul.left =
        (p j).toMul.left ≫ baseGaloisMap E Ω σ) :
    ∃ (W' : AbelianVariety ℚ) (u : Emb → (ambientBase W'.variety Ω ⟶ ambientBase E.variety Ω)),
      (∀ j, IsMonHom (u j)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Emb => ambientBase E.variety Ω)
        (ambientBase W'.variety Ω) u)) ∧
      ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
        baseGaloisMap W' Ω σ ≫ (u (σ.toAlgHom.comp j)).left =
          (u j).left ≫ baseGaloisMap E Ω σ := by
  let p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω) :=
    fun j => (split (ambientBase W.variety Ω) (Additive.ofMul (𝟙 _)) j).toMul
  have proj (T : Over (Spec (.of Ω))) (x : schemePoints (ambientBase W.variety Ω) T) (j : Fin 5) :
      x.toMul ≫ p j = (split T x j).toMul := by
    have h := (nat T _ x.toMul (Additive.ofMul (𝟙 _)) j).symm
    change x.toMul ≫ p j = (split T (Additive.ofMul (x.toMul ≫ 𝟙 _)) j).toMul at h
    rw [Category.comp_id] at h
    exact h
  have mon (j : Fin 5) : IsMonHom (p j) := by
    apply isMonHom_of_additive
    intro T x y
    rw [proj, proj, proj, map_add]
    rfl
  have lim : IsLimit (Fan.mk (f := fun _ : Fin 5 => ambientBase E.variety Ω)
      (ambientBase W.variety Ω) p) := by
    refine Fan.IsLimit.mk _
      (fun s => ((split s.pt).symm (fun j => Additive.ofMul (s.proj j))).toMul) ?_ ?_
    · intro s j
      change ((split s.pt).symm (fun z => Additive.ofMul (s.proj z))).toMul ≫ p j = s.proj j
      rw [proj]
      exact tower1644Component (split s.pt).toEquiv (fun i => s.proj i) j
    · intro s m hm
      apply Additive.ofMul.injective
      apply (split s.pt).injective
      change split s.pt (Additive.ofMul m) = split s.pt ((split s.pt).symm (fun j => Additive.ofMul (s.proj j)))
      rw [AddEquiv.apply_symm_apply]
      funext j
      apply Additive.toMul.injective
      rw [← proj]
      exact hm j
  refine ⟨W,fun j => p (algebraicFive.symm j),fun j => mon _,
    ⟨reindexWeilProduct algebraicFive.symm p lim⟩,?_⟩
  intro σ j
  obtain ⟨i,rfl⟩ := algebraicFive.surjective j
  rw [← absoluteFiveApply]
  change baseGaloisMap W Ω σ ≫ (p (algebraicFive.symm (algebraicFive (absoluteFive σ i)))).left =
    (p (algebraicFive.symm (algebraicFive i))).left ≫ baseGaloisMap E Ω σ
  rw [algebraicFive.symm_apply_apply, algebraicFive.symm_apply_apply]
  exact gal σ i

#print axioms tower1631Represented
end
end Q484.Curve
