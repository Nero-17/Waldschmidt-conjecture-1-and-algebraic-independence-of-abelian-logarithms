import Q484.JointCrystal.ManyPairSymbolicScale
import Q484.JointCrystal.ManyPairSymbolicSplit
import Q484.JointCrystal.ManyPairSymbolicFixed
import Q484.HeightFull.MarkedProjection
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightGrid Q484.Readout MvPolynomial NumberField
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {ι V K : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (h : Fin n ≃ Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [NumberField K] (g₂ : Option ι × Fin 2 → K)

local notation "Labels" => (fun _ : Option ι × Fin 2 => Empty)


open Q484.Scales Filter Q484.Signed.Direct
theorem manyPairSymbolicMoving {m D : ℕ → ℕ} (paper : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a c r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : c+135 ≤ r) :
    ∃ E : ℕ, ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let T := precision a (m i) (D i)*R^c
    let W := precision a (m i) (D i)*R^r
    ∀ {F Y U : Type} [Field F] [NumberField F] [Algebra K F] [Fintype Y]
      (q : U → MvPolynomial (Unit × P Labels) K) (v : Y → Unit → P Labels → F)
      (σ : F →ₐ[ℚ] ℂ) (J d : ℕ), (J:ℝ) ≤ T → (d:ℝ) ≤ T →
      Fintype.card Y ≤ 2^(auxU k (m i)) →
      (∀ u, (q u).totalDegree ≤ d) →
      (∀ (τ : K →ₐ[ℚ] ℂ) u, nodeMass τ 1 (q u) ≤ Real.exp T) →
      (∀ (w : InfinitePlace F) y j, ‖w.embedding (ratio (v y) j)‖ ≤ Real.exp (R^132)) →
      ∀ (u : Y → U) (l : Y → Fin n → ℕ), (∀ y, (∑ j, l y j) ≤ J) →
      let p := fun y => manyPairSymbolicJet (denom Labels) (manyPairSymbolicW h lift F g₂)
        q (v y) (u y) (l y)
      ((J*E:ℕ):ℝ) ≤ W ∧ (∀ y, (p y).totalDegree ≤ J*E) ∧
        ∑ y, nodeMass σ 1 (p y) ≤ (2:ℝ)^W := by
  obtain ⟨e,G,hG,_,hw⟩ := manyPairFixedPolynomial
    (fun i : Fin n × (Unit × P Labels) => manyPairAxes h g₂ i.1 i.2)
  obtain ⟨E,B,hB,_,hz⟩ := manyPairFixedPolynomial
    (fun i : Fin n × Fin n => streamDirectionSymbol h lift K i.1 i.2)
  refine ⟨E,?_⟩
  filter_upwards [manyPairSymbolicScale paper hk ha hc hr e E
    (show 0 ≤ 1+(n:ℝ)*(n*B) by positivity)
    (show 0 ≤ (Fintype.card (Unit × P Labels):ℝ)*G by positivity)] with i price
  intro R T W F Y U _ _ _ _ q v σ J d hj hd hcard hq hmass hx u l hl
  obtain ⟨de,ma⟩ := price J d (Fintype.card Y) hj hd hcard
  have hq' (j : U) : nodeMass σ 1 (MvPolynomial.map (algebraMap K F) (q j)) ≤ Real.exp T := by
    have hh := hmass (σ.toRingHom.comp (algebraMap K F)).toRatAlgHom j
    rw [gridNodeSimplex,MvPolynomial.map_map]
    rw [gridNodeSimplex] at hh
    exact hh
  rw [manyPairSymbolicW_eq]
  have bound := manyPairSymbolicRows (denom Labels)
    (fun t j => MvPolynomial.map (algebraMap K F) (streamDirectionSymbol h lift K t j))
    (fun t j => MvPolynomial.map (algebraMap K F) (manyPairAxes h g₂ t j))
    q v σ J d e E (Real.exp T) G B (Real.exp (R^132)) hq
    (fun i j => (hw F σ (i,j)).1) (fun i j => (hz F σ (i,j)).1)
    hG (Real.exp_pos _).le hB hq' (fun i j => (hw F σ (i,j)).2)
    (fun i j => (hz F σ (i,j)).2)
    (fun y _ j => manyPairInfiniteBound σ (ratio (v y) j) (fun w => hx w y j)) u l hl
  exact ⟨de,bound.1,bound.2.trans ma⟩

#print axioms manyPairSymbolicMoving
end
end Q484.JointCrystal
