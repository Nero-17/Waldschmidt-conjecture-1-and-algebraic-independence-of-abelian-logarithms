import Q484.JointCrystal.ManyPairSymbolicClear
import Q484.JointCrystal.ManyPairJetNorm
import Q484.HeightFull.ChosenValIdeal
import Q484.CrystalFull.JetHeightField
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.HeightGrid Q484.Smooth Q484.Readout
open Q484.Local NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
variable {ι K : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Q484.CrystalFull.Letter ι) [Field K] [NumberField K]
local notation "Labels" => (fun _ : Option ι × Fin 2 => Empty)

theorem manyPairJetUniform (g₂ : Option ι × Fin 2 → K) :
    ∃ (e : ℕ) (G : ℝ), 0 ≤ G ∧
    ∀ {F V U Y : Type} [Field F] [NumberField F] [Algebra K F]
      (lift : ι × Fin 5 → V) (q : U → MvPolynomial (Unit × P Labels) K)
      (pt : Y → Unit → P Labels → F) (D J : ℕ) (I : Ideal (𝓞 F)) (price R : ℝ),
      I ≠ ⊥ → normalizedLogNorm I ≤ price → (∀ u, (q u).totalDegree ≤ D) →
      (∀ u m, IdealClears I (algebraMap K F ((q u).coeff m))) →
      (∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
        (∀ s, coefficientCost s b (fun _ => 0) ≤ R) ∧
        ∀ (v : FinitePlace F) y j, v (ratio (pt y) j) ≤ Real.exp (b v)) →
      ∃ L : Ideal (𝓞 F), L ≠ ⊥ ∧
        normalizedLogNorm L ≤ price + (D + (e:ℝ)*J)*R + J*G + J*Real.log J ∧
        ∀ u y k, (∑ i,k i) ≤ J → gridIdealClear L
          (manyPairSymbolicJet (denom Labels) (manyPairSymbolicW h lift F g₂) q (pt y) u k) := by
  let W := fun i : Fin d × (Unit × P Labels) => manyPairAxes h g₂ i.1 i.2
  obtain ⟨e,he⟩ := (Set.finite_range fun i => (W i).totalDegree).bddAbove
  obtain ⟨a,ha,hw⟩ := Q484.CrystalFull.jetField_clear
    (fun j : Σ i, ↥(W i).support => (W j.1).coeff j.2.val)
  refine ⟨e,Real.log a,Real.log_nonneg (by exact_mod_cast ha),?_⟩
  intro F V U Y _ _ _ lift q pt D J I price R hi hprice hd hq hfin
  obtain ⟨b,hb,bcost,hh⟩ := hfin
  obtain ⟨H,hH,cost,_,clear⟩ := chosenValIdeal b (fun _ => 0) hb (fun _ => le_rfl) bcost
  let B : Ideal (𝓞 F) := Ideal.span {(a : 𝓞 F)}
  have hB : B ≠ ⊥ := natCast_span_ne_bot ha
  have hlog : normalizedLogNorm B ≤ Real.log a := by
    unfold B
    rw [normalizedLogNorm_natCast]
  obtain ⟨nz,hn⟩ := manyPairJetIdealNorm D e J hi hB hH hprice hlog cost
  refine ⟨_,nz,hn,fun u y k hk => manyPairSymbolicClear h lift g₂ q (pt y) J D e I B H
    hd (fun i j => he ⟨(i,j),rfl⟩) hq ?_ (fun j => clear _ (fun v => hh v y j)) u k hk⟩
  intro i j m
  apply idealClears_natCast
  have hc : IsIntegral ℤ ((a : K) * (W (i,j)).coeff m) := by
    by_cases hm : m ∈ (W (i,j)).support
    · exact hw ⟨(i,j),⟨m,hm⟩⟩
    · rw [notMem_support_iff.mp hm,mul_zero]
      exact isIntegral_zero
  have hf : IsIntegral ℤ (algebraMap K F ((a:K)*(W (i,j)).coeff m)) :=
    IsIntegral.map (algebraMap K F).toIntAlgHom hc
  rw [map_mul,map_natCast] at hf
  exact hf

#print axioms manyPairJetUniform
end Q484.JointCrystal

