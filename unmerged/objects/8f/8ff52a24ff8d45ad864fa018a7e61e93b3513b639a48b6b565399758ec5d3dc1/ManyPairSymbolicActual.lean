import Q484.JointCrystal.ManyPairSymbolicSplit
import Q484.JointCrystal.ManyPairSymbolicFixed
import Q484.HeightFull.MarkedProjection
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightGrid Q484.Readout MvPolynomial NumberField
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable {ι V K U : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (h : Fin n ≃ Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [NumberField K] (g₂ : Option ι × Fin 2 → K)

local notation "Labels" => (fun _ : Option ι × Fin 2 => Empty)

theorem manyPairSymbolicActual [Fintype U] (q : U → MvPolynomial (Unit × P Labels) K) :
    ∃ (d e D : ℕ) (H G B : ℝ), 0 ≤ H ∧ 0 ≤ G ∧ 0 ≤ B ∧
      ∀ {F Y : Type} [Field F] [NumberField F] [Algebra K F] [Fintype Y]
        (v : Y → Unit → P Labels → F) (σ : F →ₐ[ℚ] ℂ) (J : ℕ) (X : ℝ),
        (∀ (w : InfinitePlace F) y j, ‖w.embedding (ratio (v y) j)‖ ≤ X) →
        ∀ (u : Y → U) (k : Y → Fin n → ℕ), (∀ y, (∑ i, k y i) ≤ J) →
        let a := fun y => manyPairSymbolicJet (denom Labels) (manyPairSymbolicW h lift F g₂)
          q (v y) (u y) (k y)
        (∀ y, (a y).totalDegree ≤ J*D) ∧
        ∑ y, nodeMass σ 1 (a y) ≤ (Fintype.card Y:ℝ) *
          ((1+(n:ℝ)*(n*B))^J * ((1+Fintype.card (Unit × P Labels) * G *
            ((d+J*e:ℕ):ℝ))^J * H * (max X 1)^(d+J*e))) := by
  obtain ⟨d,H,hH,hd,hq⟩ := manyPairFixedPolynomial q
  obtain ⟨e,G,hG,_,hw⟩ := manyPairFixedPolynomial
    (fun i : Fin n × (Unit × P Labels) => manyPairAxes h g₂ i.1 i.2)
  obtain ⟨D,B,hB,_,hz⟩ := manyPairFixedPolynomial
    (fun i : Fin n × Fin n => streamDirectionSymbol h lift K i.1 i.2)
  refine ⟨d,e,D,H,G,B,hH,hG,hB,?_⟩
  intro F Y _ _ _ _ v σ J X hx u k hk
  rw [manyPairSymbolicW_eq]
  exact manyPairSymbolicRows (denom Labels) _ _ q v σ J d e D H G B X hd
    (fun i j => (hw F σ (i,j)).1) (fun i j => (hz F σ (i,j)).1)
    hG hH hB (fun i => (hq F σ i).2) (fun i j => (hw F σ (i,j)).2)
    (fun i j => (hz F σ (i,j)).2)
    (fun y _ j => manyPairInfiniteBound σ (ratio (v y) j) (fun w => hx w y j)) u k hk

#print axioms manyPairSymbolicActual
end
end Q484.JointCrystal
