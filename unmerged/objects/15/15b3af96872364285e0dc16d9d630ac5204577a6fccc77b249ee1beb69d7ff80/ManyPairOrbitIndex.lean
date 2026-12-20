import Q484.Upper.BoxTowerSide
import Q484.Stopping.SelectedBudget
import Q484.JointCrystal.CurveBoxCoefficients
import Q484.Criterion.OrbitRegisters
namespace Q484.JointCrystal
open Q484.Stopping Q484.Compression Q484.General Q484.Criterion Q484.Scales Q484.Tensor Filter
open Q484.Main (sampledIndex primeWindowSet primeWindow_mem primeWindow_supply)
open Q484.Upper Module
open scoped Classical
set_option maxHeartbeats 3000000
theorem manyPairOrbitIndex {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {v : κ → ℂ} {G : Set (κ → ℤ)}
    {k p b d : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hd : 0 < d) (hk : 0 < k) (hb : 100*d*k ≤ b)
    (hs : ∀ᶠ n in atTop, DenseSelectedAt e v G k p b d n (j n) (q n) (pool n))
    (hp : ∀ᶠ n in atTop, pool n = primeWindowSet (window b n (j n))) :
    ∀ᶠ n in atTop,
      let F := stageSystem v G d (level b d) (cutoff b) n (j n)
      let P := pool n
      let m := sampledIndex F P (q n)
      let N := m^k
      let D := degree b n (j n)
      ∀ {w : ℕ}, w ≤ d → ∀ (A : Matrix κ (Fin w) ℤ) (B : Matrix (Fin w) κ ℤ),
        B * A = 1 → (∀ y i, |A y i| ≤ (2:ℤ)^Scales.count b n (j n)) →
        ∀ (V : Submodule ℚ (κ → ℚ)), finrank ℚ V < finrank ℚ (equationSpace ℚ F) →
        Submodule.span ℤ (Set.range A.col) = rationalLattice V →
        ∀ [∀ l : ↥P, Fact l.val.Prime] [NeZero N] (hq : q n ∣ N) (hl : ∀ l : ↥P, l.val ∣ N)
          (W : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
          (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (W l))
          (z : ∀ l : ↥P, W l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
          {Γ : Type} [Group Γ] (σ : Γ →* CoordinateAut κ N) (g : Γ) (enum : Fin d ≃ κ),
          let S := samplingSubgroup e P hq hl (fun l => pulledGraph (hc l) (z l))
          let Sg := S.map (σ g).toAddEquiv.toAddMonoidHom
          let x := fun i y => A (enum y) i
          Sg.index = m ∧
          (D:ℝ)^((1:ℝ)/2 + 2*(1/(b:ℝ))*k*w) * (∏ i, ‖x i‖) ≤
            ((Sg ⊔ (ColumnMap N A).range).index : ℝ) := by
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hj := hs.mono fun _ h => h.stage
  have small := height_littleO hb' hj
  have hy : ∀ᶠ n in atTop, 4 ≤ window b n (j n) :=
    along_stages hj (P := fun n i => 4 ≤ window b n i)
      (fun i _ => (window_top hb' i).eventually (eventually_ge_atTop 4))
  filter_upwards [hs,hp,hy,primeWindow_supply hb' hj,
    (curveBoxScales hb' hs).D_top.eventually (eventually_ge_atTop 1),
    small.bound (by positivity : (0:ℝ) < 1/(4*(d:ℝ)))] with n sel heq h4 supply hD hlog
  intro F P m N D w hw' A B hBA hA V hV hspan _ _ hq hl W hc z Γ _ σ g enum S Sg x
  obtain ⟨_,_,_,_,_,_,_,_,sampling⟩ := sel.sampling
  have hi : S.index = m := (sampling _ (fun l => pulledGraph_complement (hc l) (z l))).1
  refine ⟨(registerIndex S (σ g).toAddEquiv).trans hi,?_⟩
  have hprod : D ≤ ∏ l ∈ P, l := by
    unfold P
    rw [heq]
    have hcard : 16 * Scales.count b n (j n) ≤ (primeWindowSet (window b n (j n))).card := supply.2
    exact pow_le_product (by omega)
      (fun l hl => ⟨(primeWindow_mem hl).1.le,(primeWindow_mem hl).2.1⟩) (by omega)
  have ht : D ≤ (Sg ⊔ (ColumnMap N A).range).index := by
    rw [columnMap_range N A _ hspan]
    exact (rational_smaller_budget e P hq hl F W hc σ g z V hV D hprod).1
  have hx : ∀ i, x i ≠ 0 := by
    intro i hi
    have hzero (y : κ) : A y i = 0 := by
      obtain ⟨z,rfl⟩ := enum.surjective y
      exact congrFun hi z
    have he := congrArg (fun C : Matrix (Fin w) (Fin w) ℤ => C i i) hBA
    simp [Matrix.mul_apply,hzero] at he
  have hmax (i : Fin w) : ‖x i‖ ≤ (2:ℝ)^Scales.count b n (j n) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro y
    rw [Int.norm_eq_abs]
    exact_mod_cast hA (enum y) i
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
  have hbcast : (100:ℝ)*d*k ≤ b := by exact_mod_cast hb
  have hle := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 100*d*k) hbcast
  refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD'
    (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num)) (Nat.cast_nonneg k))
      (Nat.cast_nonneg w)) (1/2:ℝ))) (by positivity)) ?_
  apply test_product_budget hd hk hw' x hx (B := (2:ℝ)^Scales.count b n (j n)) (by positivity) hmax hD' (by exact_mod_cast ht)
  change ‖Real.log ((2:ℝ)^Scales.count b n (j n))‖ ≤ 1/(4*(d:ℝ))*‖Real.log (D:ℝ)‖ at hlog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hD')] at hlog
  exact (le_abs_self _).trans hlog

#print axioms manyPairOrbitIndex
end Q484.JointCrystal
