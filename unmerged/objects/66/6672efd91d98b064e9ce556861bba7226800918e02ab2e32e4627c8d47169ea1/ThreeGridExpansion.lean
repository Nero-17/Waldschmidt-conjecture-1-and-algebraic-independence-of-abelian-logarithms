import Q484.Readout.NodeDerivativeSeries
import Q484.HeightComplex.TaylorGenerators
import Q484.Readout.NodeDerivativeBound

namespace Q484.ChartPhysical
open Q484.Readout Q484.Height Q484.PositiveSection MvPolynomial Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
variable {K Vars ι : Type} [Field K] [Algebra K ℂ] {d : ℕ}

def threeGridPack : MvPolynomial (Vars ⊕ ι) K →+* MvPolynomial Vars (MvPolynomial ι K) :=
  eval₂Hom (C.comp C) (Sum.elim X (fun i => C (X i)))

theorem threeGridPack_eval (x : Vars → ℂ) (b : ι → ℂ) (p : MvPolynomial (Vars ⊕ ι) K) :
    eval₂Hom (eval₂Hom (algebraMap K ℂ) b) x (threeGridPack p) =
      eval (Sum.elim x b) (MvPolynomial.map (algebraMap K ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [threeGridPack]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,hp,map_X,eval_X]
    cases j <;> simp [threeGridPack]

variable [Fintype Vars] [Fintype ι]

def threeGridField (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
    (i : Fin d) : Vars ⊕ ι → MvPolynomial (Vars ⊕ ι) K :=
  Sum.elim (fun _ => 0) (W i)

def threeGridTaylor (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
    (q : MvPolynomial (Vars ⊕ ι) K) (k : Fin d → ℕ) :=
  threeGridPack (nodeDerivativePolynomial (zeroWordD (threeGridField W)) q k)

theorem threeGridExpansion (W : Fin d → ι → MvPolynomial (Vars ⊕ ι) K)
    (q : MvPolynomial (Vars ⊕ ι) K) (x : Vars → ℂ)
    (v : Fin d → Fin d → ℂ) (c : Fin d → ℂ) (g : (Fin d → ℂ) → ι → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (fun z => g z j) c)
    (hd : ∀ (u : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => g (c + ∑ i, (a • u) i • v i) j)
        (∑ i, u i * eval (Sum.elim x (g (c + ∑ l, (t • u) l • v l)))
          (MvPolynomial.map (algebraMap K ℂ) (W i j))) t) :
    let f := fun z => eval (Sum.elim x (g z)) (MvPolynomial.map (algebraMap K ℂ) q)
    AnalyticAt ℂ f c ∧ ∀ᶠ w in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (g c)) x
        (threeGridTaylor W q k) * ∏ i, w i ^ k i) (f (c + ∑ i, w i • v i)) := by
  intro f
  have haz (j : Vars ⊕ ι) : AnalyticAt ℂ (fun z => Sum.elim x (g z) j) c := by
    cases j with
    | inl => exact analyticAt_const
    | inr a => exact ha a
  refine ⟨?_,?_⟩
  · unfold f
    induction q using MvPolynomial.induction_on with
    | C a => simp only [map_C,eval_C]; exact analyticAt_const
    | add p r hp hr => simp only [map_add]; exact hp.add hr
    | mul_X p j hp => simp only [map_mul,map_X,eval_X]; exact hp.mul (haz j)
  let shift : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z => ∑ j, z j • v j
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  let z := fun w : Fin d → ℂ => Sum.elim x (g (c + shift w))
  have hzero : z 0 = Sum.elim x (g c) := by simp [z]
  have hz (j) : AnalyticAt ℂ (fun w => z w j) 0 := by
    let T := fun w => c + shift w
    have he : AnalyticAt ℂ (fun w => Sum.elim x (g w) j) (T 0) := by
      simpa [T] using haz j
    have hs : AnalyticAt ℂ T 0 :=
      analyticAt_const.add (shift.toContinuousLinearMap.analyticAt _)
    have hcomp := he.comp hs
    exact hcomp
  have hstep (u : Fin d → ℂ) (j : Vars ⊕ ι) : ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => z (a • u) j)
        (∑ i, u i * eval (z (t • u)) (MvPolynomial.map (algebraMap K ℂ)
          (zeroWordD (threeGridField W) i (X j)))) t := by
    simp only [taylorWordX]
    cases j with
    | inl a =>
      filter_upwards with t
      simp only [threeGridField,Sum.elim_inl,map_zero,mul_zero,Finset.sum_const_zero]
      exact hasDerivAt_const t (x a)
    | inr a => exact hd u a
  filter_upwards [nodeDerivativeFamily (algebraMap K ℂ) (zeroWordD (threeGridField W)) z hz hstep q]
    with w hw
  refine hw.congr_fun ?_
  intro k
  rw [hzero,threeGridTaylor,threeGridPack_eval]
#print axioms threeGridExpansion
end
end Q484.ChartPhysical
