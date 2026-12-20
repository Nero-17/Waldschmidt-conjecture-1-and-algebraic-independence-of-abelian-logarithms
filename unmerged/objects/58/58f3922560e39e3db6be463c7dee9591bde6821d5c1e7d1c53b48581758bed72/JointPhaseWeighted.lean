import Q484.CrystalFull.JointPhaseLetter
import Q484.CrystalFull.JointPhaseIndex
import Q484.JointCrystal.CurveBoxAtStage

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.CrystalFull
open Q484.Readout Q484.Local Q484.FourierCut Q484.Smooth Q484.Arch Q484.Geometry Q484.Spread Q484.TangentBase
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n d N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ) (c : E.parameters (Fin n)) (good : chartGood c)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (r : FullGrid (Fin n) N → (F →+* ℂ) → ℝ)
    (z : FullGrid (Fin n) N → (F →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (dir : gridDirections (E := E) C c good Q label (shiftBlock h) r z)
    (h0 : ∀ x, chartKeep C Q label x → ∀ ψ v, (∀ l, ‖v l‖ = 1) →
      z x ψ v (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v (h.symm (.inl ())))

include dir h0 in
theorem joint_grid_series :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
      SectionDirectionsL (E := E) C c good (fun l => D l) ∧
      ∀ x (ψ : F →+* ℂ) (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) → ∀ u,
        HasSum (fun k => ψ (letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h)
          (fun l => D l) x u k) * ∏ j, ((r x ψ : ℂ) * v j) ^ k j) (z x ψ v u) := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hd,hzero,hs⟩ := dir
  refine ⟨D,hd,?_⟩
  intro x ψ v hv u
  let w := fun j => (r x ψ : ℂ) * v j
  by_cases hx : chartKeep C Q label x
  · rw [letterCoordinates, dif_pos hx]
    rcases u with ⟨⟩ | ⟨j,t⟩
    · rw [h0 x hx ψ v hv]
      simpa only [Sum.elim_inl, map_div₀, map_natCast, w] using
        affineJet_hasSum ((x.1.val : F) / N) (h.symm (.inl ())) ψ w
    · exact inflateJet_hasSum ψ (shiftBlock h j) _ w (hs x hx ψ v j t hv)
  · simp only [letterCoordinates, dif_neg hx, Pi.zero_apply, map_zero, zero_mul, hzero x hx ψ v hv]
    exact hasSum_zero

include dir h0 in
theorem joint_grid_holomorphic {G T : Type} (J deg : ℕ) (bound : ℝ)
    (q : T → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (hq : ∀ t, (q t).totalDegree ≤ deg)
    (hb : ∀ t (τ : F →+* ℂ) j, ‖τ ((q t).coeff j)‖ ≤ bound)
    (ψ : G → F →+* ℂ) (perm : G → Equiv.Perm (Fin d → ZMod N))
    (keep : (Fin d → ZMod N) → Prop)
    (f : (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ) (v : Fin d → Fin d → ℂ)
    {Ω : Set (Fin d → ℝ)} {eta radius W : ℝ} (hg : generatorBalls f Ω eta radius W)
    (heta : 0 < eta) (hW : 1 ≤ W) (hr : ∀ x τ, 0 < r x τ)
    (matchChart : ∀ g y, keep y →
      let x := Q484.FourierCut.gridPoint (torsionEquiv d N (perm g y))
      let a := jointLabel h N y
      3 * eta ≤ Metric.infDist x Ωᶜ →
      ∃ R : ℝ, r a (ψ g) < R ∧
        (∀ t : Fin d → ℂ, ‖t‖ < R → ‖∑ j, t j • v j‖ ≤ radius) ∧
        ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) →
          z a (ψ g) w = f ((fun i => (x i : ℂ)) + ∑ j, ((r a (ψ g) : ℂ) * w j) • v j)) :
    letI := (sectionConstants C).toAlgebra
    ∃ D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U),
      SectionDirectionsL (E := E) C c good (fun l => D l) ∧
      let B := fun y => letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h)
        (fun l => D l) (jointLabel h N y)
      let Z := fun t => shiftedJet (jetIndices d J) (globalJetOrder (Fin d → ZMod N) d J) 1
        (fun y => letterCoeff (q t) (B y))
      ∀ g t, ∃ (p : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
          (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → F),
        Z t = shiftedJet (jetIndices d J) (globalJetOrder (Fin d → ZMod N) d J) 1 coeff ∧
        p.totalDegree ≤ deg ∧ (∀ (τ : F →+* ℂ) j, ‖τ (p.coeff j)‖ ≤ bound) ∧
        ∀ y, keep y →
          3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm g y))) Ωᶜ →
          ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J →
            ψ g (coeff y k) =
              holoMultiDeriv v k (conjugatePolynomial (ψ g) p f)
                (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm g y)) j : ℂ)) /
                  ∏ j, ((k j).factorial : ℂ) := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hD,hs⟩ := joint_grid_series h C c good Q label r z dir h0
  refine ⟨D,hD,?_⟩
  intro B Z g t
  refine ⟨q t,fun y => letterCoeff (q t) (B y),rfl,hq t,hb t,?_⟩
  intro y hy hx k _
  obtain ⟨R,hrR,hv,hm⟩ := matchChart g y hy hx
  refine joint_letter_conjugate (q t) B (ψ g) y f v hg _
    ((show eta < 3 * eta by linarith).trans_le hx) hW (hr _ _) hrR hv ?_ k
  intro w hw u
  rw [← hm w hw]
  exact hs _ _ w hw u

include h0 in
theorem joint_grid_match
    (htube : ∀ x, chartKeep C Q label x → ∀ (ψ : F →+* ℂ) (v : Fin d → ℂ) j u w,
      (∀ l, ‖v l‖ = 1) →
      sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
        (fun l => (r x ψ : ℂ) * v (shiftBlock h j l)) w → z x ψ v (.inr (j,u)) = w)
    (x : FullGrid (Fin n) N) (hx : chartKeep C Q label x)
    (ψ : F →+* ℂ) (v : Fin d → ℂ) (hv : ∀ l, ‖v l‖ = 1)
    (a : Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (ha : a (.inl ()) = (x.1.val : ℂ) / N + (r x ψ : ℂ) * v (h.symm (.inl ())))
    (hs : ∀ j u, sectionTube C c good ψ (gridBlock Q label x j) (C.coord u)
      (fun l => (r x ψ : ℂ) * v (shiftBlock h j l)) (a (.inr (j,u)))) :
    z x ψ v = a := by
  funext i
  rcases i with ⟨⟩ | ⟨j,u⟩
  · exact (h0 x hx ψ v hv).trans ha.symm
  · exact htube x hx ψ v j u _ hv (hs j u)

end Q484.CrystalFull
