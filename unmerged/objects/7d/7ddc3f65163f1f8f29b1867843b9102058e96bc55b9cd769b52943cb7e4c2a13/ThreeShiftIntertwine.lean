import Q484.JointCrystal.CurveTateFinite

namespace Q484.MixedSlots
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000

private def threePairAction {N : ℕ} (f : (ZMod N × ZMod N) →+ (ZMod N × ZMod N))
    (S : Mat2 (ZMod N)) : Mat2 (ZMod N) :=
  Matrix.of fun i j => if i = 0 then (f (S 0 j,S 1 j)).1 else (f (S 0 j,S 1 j)).2

private theorem threePairAction_mul {N : ℕ} (f : (ZMod N × ZMod N) →+ (ZMod N × ZMod N))
    (S : Mat2 (ZMod N)) : threePairAction f S = threePairAction f 1 * S := by
  let l := f.toZModLinearMap N
  have he (j : Fin 2) : l (S 0 j,S 1 j) =
      S 0 j • l (1,0) + S 1 j • l (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  have hf (j : Fin 2) : f (S 0 j,S 1 j) = S 0 j • f (1,0) + S 1 j • f (0,1) := he j
  ext i j
  fin_cases i <;> simp [threePairAction,Matrix.mul_apply,Fin.sum_univ_two,hf] <;> ring

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E₀ E : WeierstrassCurve.Affine K} (d₀ : CurveBetti E₀ L) (d : CurveBetti E L)

/-- Columns are the native coordinates of the images of the two torsion generators. -/
def threeBettiMatrix (N : ℕ) (hn : N ≠ 0)
    (q : Point (E₀.baseChange L) →+ Point (E.baseChange L)) : Mat2 (ZMod N) :=
  threePairAction ((d.basis N hn).toAddMonoidHom.comp
    ((torsionProjection N q).comp (d₀.basis N hn).symm.toAddMonoidHom)) 1

theorem three_betti_intertwine (N : ℕ) (hn : N ≠ 0)
    (q : Point (E₀.baseChange L) →+ Point (E.baseChange L))
    (hq : ∀ (γ : L ≃ₐ[K] L) x, q (γ • x) = γ • q x) (γ : L ≃ₐ[K] L) :
    d.finiteMatrix N hn γ * threeBettiMatrix d₀ d N hn q =
      threeBettiMatrix d₀ d N hn q * d₀.finiteMatrix N hn γ := by
  let f := (d.basis N hn).toAddMonoidHom.comp
    ((torsionProjection N q).comp (d₀.basis N hn).symm.toAddMonoidHom)
  have hc (v : ZMod N × ZMod N) :
      Q484.Height.pureColumn N (d.basis N hn) γ (f v) =
        f (Q484.Height.pureColumn N (d₀.basis N hn) γ v) := by
    change d.basis N hn (torsionTranslate N γ ((d.basis N hn).symm
      (d.basis N hn (torsionProjection N q ((d₀.basis N hn).symm v))))) =
      d.basis N hn (torsionProjection N q ((d₀.basis N hn).symm
        (d₀.basis N hn (torsionTranslate N γ ((d₀.basis N hn).symm v)))))
    rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
    apply congrArg (d.basis N hn)
    exact Subtype.ext (hq γ ((d₀.basis N hn).symm v).val).symm
  change d.finiteMatrix N hn γ * threePairAction f 1 =
    threePairAction f 1 * d₀.finiteMatrix N hn γ
  rw [← d.finiteAction, ← threePairAction_mul]
  ext i j
  fin_cases i <;> simp [CurveBetti.finiteMatrix,pureBlock,threePairAction,hc]

theorem three_finite_intertwine (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 0)
    (q : Point (E₀.baseChange L) →+ Point (E.baseChange L))
    (hq : ∀ (γ : L ≃ₐ[K] L) x, q (γ • x) = γ • q x)
    (m : ℕ) (hm : ¬ ℓ ∣ m) (R : Mat2 (ZMod ℓ))
    (hR : threeBettiMatrix d₀ d ℓ hℓ q = (m : ZMod ℓ) • R) (γ : L ≃ₐ[K] L) :
    d.finiteMatrix ℓ hℓ γ * R = R * d₀.finiteMatrix ℓ hℓ γ := by
  have he := three_betti_intertwine d₀ d ℓ hℓ q hq γ
  rw [hR,Matrix.mul_smul,Matrix.smul_mul] at he
  have hn : (m : ZMod ℓ) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hm
  ext i j
  exact mul_left_cancel₀ hn (congrArg (fun S : Mat2 (ZMod ℓ) => S i j) he)

#print axioms three_betti_intertwine
#print axioms three_finite_intertwine
end
end Q484.MixedSlots
