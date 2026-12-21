import Q484.HeightComplex.FrameGrid
import Q484.HeightComplex.TaylorGenerators

namespace Q484.Height.MarkedProjection
open MvPolynomial Filter Topology Q484.PositiveSection
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem framePolynomialDeriv {σ : Type} [Fintype σ]
    (v : ℂ → σ → ℂ) (V : σ → MvPolynomial σ ℂ) (w : ℂ)
    (hv : ∀ j, HasDerivAt (fun y => v y j) (eval (v w) (V j)) w)
    (q : MvPolynomial σ ℂ) :
    HasDerivAt (fun y => eval (v y) q) (eval (v w) (∑ j, V j * pderiv j q)) w := by
  let D := zeroWordD (fun _ : Fin 1 => V) 0
  have hX (j : σ) : D (X j) = V j := taylorWordX (fun _ : Fin 1 => V) 0 j
  change HasDerivAt _ (eval (v w) (D q)) w
  induction q using MvPolynomial.induction_on with
  | C c =>
    have hc : D (C c) = 0 := D.map_algebraMap c
    simp only [hc, eval_C, map_zero]
    exact hasDerivAt_const w c
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a j ha =>
    simp only [D.leibniz, smul_eq_mul, hX, map_add, map_mul, eval_X]
    convert ha.mul (hv j) using 1
    ring

variable {I : Type} {K : I → Type} {d : ℕ}

def FrameForms.fwPath (A : FrameForms K d) (E : EllipticChart K)
    (i : I) (x : Fin d → ℂ) (w : ℂ) : Unit × P K → ℂ :=
  affine (E.values (A.x x) (fun l => A.z l x + (w - A.z i x)) (fun l => A.t l x)
    (fun l j => A.γ l j x - E.ζ (E.q l j) * (w - A.z i x)))

def EllipticChart.fwVector (E : EllipticChart K) :=
  frameW E.g₂ (fun l j => E.Y (E.q l j)) ⟨0,fun _ => 1,fun _ => 0,fun _ _ => 0⟩

theorem FrameForms.fwPath_center (A : FrameForms K d) (E : EllipticChart K)
    (i : I) (x : Fin d → ℂ) :
    A.fwPath E i x (A.z i x) = A.chart E x := by
  simp [fwPath,chart,values]

theorem FrameForms.fwChain [Finite I] [∀ l, Finite (K l)] [Fintype (Unit × P K)]
    (A : FrameForms K d) (E : EllipticChart K) (i : I) (x : Fin d → ℂ)
    (h₀ : ∀ l, E.S (A.z l x) ≠ 0)
    (h₁ : ∀ l j, E.S (A.z l x + E.q l j) ≠ 0)
    (h₂ : ∀ l j, E.X (A.z l x) - E.X (E.q l j) ≠ 0) :
    ∀ᶠ w in 𝓝 (A.z i x), ∀ q : MvPolynomial (Unit × P K) ℂ,
      eval (A.fwPath E i x w) (∑ j, E.fwVector j * pderiv j q) =
        deriv (fun y => eval (A.fwPath E i x y) q) w := by
  let z := fun l (w : ℂ) => A.z l x + (w - A.z i x)
  let γ := fun (w : ℂ) l j => A.γ l j x - E.ζ (E.q l j) * (w - A.z i x)
  let a : Frame K ℂ := ⟨0,fun _ => 1,fun _ => 0,fun _ _ => 0⟩
  have hs := frameSafe E.S E.X z E.q (A.z i x) E.hd.continuous
    (fun l => by simpa [z] using (E.hX _ (h₀ l)).continuousAt)
    (fun l => by unfold z; fun_prop) (by simpa [z] using h₀)
    (by simpa [z] using h₁) (by simpa [z] using h₂)
  filter_upwards [hs] with w hw
  have hz (l : I) : HasDerivAt (z l) (a.z l) w := by
    simpa [z,a] using (((hasDerivAt_id' w).sub_const (A.z i x)).const_add (A.z l x))
  have hg (l : I) (j : K l) : HasDerivAt (fun y => γ y l j)
      (a.alpha l j - E.ζ (E.q l j) * a.z l + E.q l j * a.t l) w := by
    simpa [γ,a] using ((((hasDerivAt_id' w).sub_const (A.z i x)).const_mul
      (E.ζ (E.q l j))).const_sub (A.γ l j x))
  intro q
  refine (framePolynomialDeriv (A.fwPath E i x) E.fwVector w ?_ q).deriv.symm
  intro j
  have he := frameW_eval (RingHom.id ℂ) E.g₂ (fun l s => E.Y (E.q l s)) a
    (A.fwPath E i x w) j
  have hm : a.map (RingHom.id ℂ) = a := rfl
  simp only [MvPolynomial.map_id, RingHom.id_apply, hm] at he
  change HasDerivAt _ (eval _ (frameW E.g₂ (fun l s => E.Y (E.q l s)) a j)) w
  rw [he]
  exact affine_deriv E a (fun _ => A.x x) (fun y l => z l y) (fun _ l => A.t l x)
    γ w (hasDerivAt_const _ _) hz (fun _ => hasDerivAt_const _ _) hg hw.1 hw.2.1 hw.2.2 j

#print axioms FrameForms.fwChain
end
end Q484.Height.MarkedProjection
