import JActualTower1631Represented
namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "Emb" => (DescentField →ₐ[ℚ] Ω)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem tower1638Functor (W E : AbelianVariety ℚ)
    (R : Over (Spec (.of Ω)) → Type*) [∀ T, AddCommGroup (R T)]
    (pull : ∀ {T U : Over (Spec (.of Ω))}, (T ⟶ U) → R U →+ R T)
    (reprW : ∀ T, schemePoints (ambientBase W.variety Ω) T ≃+ R T)
    (decomp : ∀ T, R T ≃+ (Fin 5 → schemePoints (ambientBase E.variety Ω) T))
    (reprNat : ∀ (T U : Over (Spec (.of Ω))) (a : T ⟶ U)
      (x : schemePoints (ambientBase W.variety Ω) U),
      reprW T (Additive.ofMul (a ≫ x.toMul)) = pull a (reprW U x))
    (decompNat : ∀ (T U : Over (Spec (.of Ω))) (a : T ⟶ U) (x : R U) (j : Fin 5),
      (decomp T (pull a x) j).toMul = a ≫ (decomp U x j).toMul)
    (gal : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      let p := decomp (ambientBase W.variety Ω)
        (reprW (ambientBase W.variety Ω) (Additive.ofMul (𝟙 _)))
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).toMul.left =
        (p j).toMul.left ≫ baseGaloisMap E Ω σ) :
    ∃ (W' : AbelianVariety ℚ) (u : Emb → (ambientBase W'.variety Ω ⟶ ambientBase E.variety Ω)),
      (∀ j, IsMonHom (u j)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Emb => ambientBase E.variety Ω)
        (ambientBase W'.variety Ω) u)) ∧
      ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
        baseGaloisMap W' Ω σ ≫ (u (σ.toAlgHom.comp j)).left =
          (u j).left ≫ baseGaloisMap E Ω σ := by
  refine tower1631Represented W E (fun T => (reprW T).trans (decomp T)) ?_ gal
  intro T U a x j
  change (decomp T (reprW T (Additive.ofMul (a ≫ x.toMul))) j).toMul =
    a ≫ (decomp U (reprW U x) j).toMul
  rw [reprNat T U a x]
  exact decompNat T U a (reprW U x) j

#print axioms tower1638Functor
end
end Q484.Curve
