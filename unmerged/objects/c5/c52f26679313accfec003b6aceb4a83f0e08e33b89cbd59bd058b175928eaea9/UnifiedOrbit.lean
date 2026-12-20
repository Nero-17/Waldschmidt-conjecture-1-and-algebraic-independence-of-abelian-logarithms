import Q484.Signed.CyclotomicLayerConj
import Q484.SignedFull.UnifiedOpen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Fintype.Pigeonhole
namespace Q484.Signed
open Set Filter Topology
set_option maxHeartbeats 1400000

theorem unified_orbit {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (N : Subgroup G) [N.Normal] [CompactSpace N]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (γ : G)
    (c : N → M) (hc : Continuous c) :
    ∃ d : ℕ, d ≠ 0 ∧ (fun x : N => (γ ^ d) • c (signedConj N (γ ^ d) x)) = c := by
  let F : G → N → M := fun a x => a • c (signedConj N a x)
  have hF : Continuous (fun ax : G × N => F ax.1 ax.2) := by
    have h : Continuous (fun ax : G × N => signedConj N ax.1 ax.2) :=
      ((continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul
        continuous_fst).subtype_mk _
    exact continuous_fst.smul (hc.comp h)
  have hf (g : G) : IsOpen {a : G | F a = F g} := by
    have hgg : Continuous (fun ax : G × N => F g ax.2) :=
      hF.comp (continuous_const.prodMk continuous_snd)
    have cl : IsClosed {ax : G × N | F ax.1 ax.2 ≠ F g ax.2} :=
      (isClosed_discrete (s := {y : M × M | y.1 ≠ y.2})).preimage (hF.prodMk hgg)
    have ho := (isClosedMap_fst_of_compactSpace _ cl).isOpen_compl
    convert ho using 1
    ext a
    simp [funext_iff]
  have fin : (Set.range F).Finite := by
    letI : TopologicalSpace (N → M) := ⊥
    letI : DiscreteTopology (N → M) := ⟨rfl⟩
    have con : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro g
      apply ContinuousAt.congr (continuousAt_const (y := F g))
      filter_upwards [(hf g).mem_nhds (show F g = F g from rfl)] with a ha
      exact Eq.symm ha
    haveI : CompactSpace (Set.range F) := isCompact_iff_compactSpace.mp (isCompact_range con)
    exact Set.finite_coe_iff.mp (finite_of_compact_of_discrete)
  letI := fin.fintype
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨F (γ ^ i),γ ^ i,rfl⟩ : Set.range F))
  have eq : F (γ ^ i) = F (γ ^ j) := congrArg Subtype.val he
  clear he
  wlog hlt : i < j generalizing i j
  · exact this j i hne.symm eq.symm (by omega)
  refine ⟨j-i,by omega,?_⟩
  funext x
  have h := congrFun eq (signedConj N (γ ^ i)⁻¹ x)
  have h₁ : signedConj N (γ ^ i) (signedConj N (γ ^ i)⁻¹ x) = x := by
    apply Subtype.ext
    change (γ ^ i)⁻¹ * ((γ ^ i)⁻¹⁻¹ * x.val * (γ ^ i)⁻¹) * γ ^ i = x.val
    group
  have hj : γ ^ j = γ ^ i * γ ^ (j-i) := by rw [← pow_add,Nat.add_sub_of_le hlt.le]
  have h₂ : signedConj N (γ ^ j) (signedConj N (γ ^ i)⁻¹ x) = signedConj N (γ ^ (j-i)) x := by
    rw [hj]
    apply Subtype.ext
    change (γ ^ i * γ ^ (j-i))⁻¹ * ((γ ^ i)⁻¹⁻¹ * x.val * (γ ^ i)⁻¹) * (γ ^ i * γ ^ (j-i)) =
      (γ ^ (j-i))⁻¹ * x.val * γ ^ (j-i)
    group
  unfold F at h
  rw [h₁,h₂,hj,mul_smul] at h
  exact (MulAction.injective (γ ^ i)) h.symm
#print axioms unified_orbit
theorem unified_layer_orbit {p : ℕ} {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (tower : ℕ → Subgroup G)
    [∀ i, (tower i).Normal] [∀ i, CompactSpace (tower i)]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (γ : G)
    (n : ℕ) (b : kummerLayer p tower M n) :
    ∃ d : ℕ, d ≠ 0 ∧ (cyclotomicLayerConj p tower M γ n : _ → _)^[d] b = b := by
  induction b using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨d,hd,hc⟩ := unified_orbit (tower n) γ c.val c.property.2.2
    have h (k : ℕ) :
        (cyclotomicLayerConj p tower M γ n : _ → _)^[k] (QuotientAddGroup.mk c) =
          QuotientAddGroup.mk (cyclotomicLayerCochain p tower M (γ ^ k) n c) := by
      induction k with
      | zero =>
        rw [Function.iterate_zero_apply,pow_zero]
        congr 1
        apply Subtype.ext
        funext x
        rw [cyclotomicLayerCochain_apply,one_smul]
        apply congrArg c.val
        apply Subtype.ext
        change x.val = (1 : G)⁻¹ * x.val * 1
        group
      | succ k ih =>
        rw [Function.iterate_succ_apply',ih,cyclotomicLayerConj_mk,pow_succ']
        congr 1
        apply Subtype.ext
        funext x
        rw [cyclotomicLayerCochain_apply,cyclotomicLayerCochain_apply,
          cyclotomicLayerCochain_apply,mul_smul]
        apply congrArg (fun y => γ • γ ^ k • c.val y)
        apply Subtype.ext
        change (γ ^ k)⁻¹ * (γ⁻¹ * x.val * γ) * γ ^ k =
          (γ * γ ^ k)⁻¹ * x.val * (γ * γ ^ k)
        group
    refine ⟨d,hd,(h d).trans ?_⟩
    exact congrArg (QuotientAddGroup.mk' (kummerLayerB p tower M n)) (Subtype.ext hc)
#print axioms unified_layer_orbit
open PowerSeries
open scoped PowerSeries.WithPiTopology
theorem unified_actual_tate {p : ℕ} [Fact p.Prime] {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (tower : ℕ → Subgroup G)
    [∀ i, (tower i).Normal] (hc : ∀ i, IsClosed (tower i : Set G))
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (γ : G)
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    {J : Type*} [AddCommGroup J] [Module (PowerSeries ℤ_[p]) J]
    (up : ∀ n m, n ≤ m → kummerLayer p tower M n →+ kummerLayer p tower M m)
    [DirectedSystem (kummerLayer p tower M) (up · · ·)]
    (down : ∀ n, V (n+1) →+ V n) (proj : ∀ n, J →+ V n)
    (f : ∀ n, V n →+ kummerLayer p tower M n →+ ZMod (p ^ n))
    (adj : ∀ n t w, f (n+1) t (up n (n+1) (Nat.le_succ n) w) =
      ↑(p * (f n (down n t) w).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (u : (PowerSeries ℤ_[p])ˣ) (hu : u.val * (X + 1) = 1)
    (cov : ∀ n j w, f n (proj n j) (cyclotomicLayerConj p tower M γ n w) =
      f n (proj n (u.val • j)) w) :
    continuousTateAction p (selmerSignedPairing p up down proj f adj compat).choose := by
  letI : ∀ i, CompactSpace (tower i) := fun i => isCompact_iff_compactSpace.mp (hc i).isCompact
  exact unified_layer up down proj f adj compat (cyclotomicLayerConj p tower M γ) u hu cov
    (unified_layer_orbit tower γ)
#print axioms unified_actual_tate
end Q484.Signed
