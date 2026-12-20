import Q484.HeightFull.VectorArchPeriods
import Q484.HeightComplex.PeriodDomain
import Q484.HeightFull.RankAnalyticPeriodPole
import Q484.HeightFull.HValueJetPeriodLong
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 1300000
variable {G K : Type} [AddCommGroup G] [Field K]
theorem torsion_b_coset_arch (g : K →+* ℂ) (x b : G → K) (N : ℕ) (pos : 0 < N)
    {B : ℝ} (hB : 0 ≤ B)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ‖g (x P)‖ ≤ B^2)
    (sq : ∀ P T, N • P = 0 → N • T = 0 → P ≠ 0 → T ≠ 0 → P ≠ T → P ≠ -T →
      (b P + b T - b (P+T))^2 = x P + x T + x (P+T))
    (T : G) (ht : N • T = 0) (nt : T ≠ 0) : ‖g (b T)‖ ≤ 2*B := by
  obtain ⟨R,hr,out⟩ := trace_slope_outside card T ht nt pos
  let s := fun i : ℕ => g (b (R+i • T) + b T - b (R+i • T+T))
  have tel := trace_slope_telescope (g ∘ b) R T N s ht (by
    intro i _
    simp only [s, Function.comp_apply, map_sub,map_add,add_nsmul,one_nsmul,← add_assoc]
    ring)
  have hs (i : ℕ) : ‖s i‖ ≤ 2*B := by
    obtain ⟨ne,ne₁,ne₂,_⟩ := trace_slope_orbit_outside ht out i
    have kill : N • (R+i • T) = 0 := by
      rw [nsmul_add,← mul_nsmul,Nat.mul_comm i N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
    have nn : R+i • T+T ≠ 0 := fun e => ne₂ (eq_neg_of_add_eq_zero_left e)
    apply le_of_sq_le_sq _ (by positivity)
    rw [← norm_pow]
    unfold s
    rw [← map_pow,sq _ _ kill ht ne nt ne₁ ne₂,map_add,map_add]
    have sum := norm_add_le (g (x (R+i • T)) + g (x T)) (g (x (R+i • T+T)))
    have hk : N • (R+i • T+T) = 0 := by rw [nsmul_add,kill,ht,add_zero]
    nlinarith only [sum,norm_add_le (g (x (R+i • T))) (g (x T)),hx _ kill ne,
      hx _ ht nt,hx _ hk nn,sq_nonneg B]
  have hn := (norm_sum_le (Finset.range N) s).trans
    (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => hs i))
  rw [← tel,norm_mul,Complex.norm_natCast,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hn
  exact le_of_mul_le_mul_left hn (by positivity : (0:ℝ) < N)

#print axioms torsion_b_coset_arch
open Filter Topology

theorem signed_double_poles (K D : Set ℂ) (hK : IsCompact K) (f : ℂ → ℂ)
    (reg : ∀ p ∈ K, p ∉ D → ContinuousAt f p)
    (pole : ∀ p ∈ K, p ∈ D → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)^2*f z = g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ D, ε ≤ ‖z-p‖) → ‖f z‖ ≤ C / ε^2 := by
  classical
  have localBound : ∀ p ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 p,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε^2 ≤ c := by
    intro p hp
    by_cases hd : p ∈ D
    · obtain ⟨g,hg,he⟩ := pole p hp hd
      refine ⟨‖g p‖ + 1, by positivity, ?_⟩
      filter_upwards [he, hg.norm.eventually (gt_mem_nhds (lt_add_one ‖g p‖))] with z hz hb
      intro ε hε _ ha
      have hn : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le (ha p hd)))
      calc
        _ ≤ ‖f z‖ * ‖z-p‖^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (ha p hd) _) (norm_nonneg _)
        _ = ‖g z‖ := by rw [← hz hn, norm_mul, norm_pow, mul_comm]
        _ ≤ _ := le_of_lt hb
    · refine ⟨‖f p‖ + 1, by positivity, ?_⟩
      filter_upwards [(reg p hp hd).norm.eventually (gt_mem_nhds (lt_add_one ‖f p‖))] with z hz
      intro ε hpos hε _
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by linarith) hε)).trans (le_of_lt hz)
  choose c hc hl using localBound
  let U (p : ℂ) (hp : p ∈ K) := {z : ℂ | ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε^2 ≤ c p hp}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : K => interior (U p.val p.property)) (fun _ => isOpen_interior)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z,hz⟩, mem_interior_iff_mem_nhds.mpr (hl z hz)⟩)
  refine ⟨∑ p ∈ s, c p.val p.property, Finset.sum_nonneg (fun p _ => hc _ _), ?_⟩
  intro z hz ε hε he ha
  obtain ⟨p,hp,hz'⟩ := Set.mem_iUnion₂.mp (hs hz)
  have hmem : z ∈ U p.val p.property := interior_subset hz'
  exact (le_div_iff₀ (pow_pos hε 2)).mpr ((hmem ε hε he ha).trans
    (Finset.single_le_sum (f := fun p : K => c p.val p.property) (fun p _ => hc _ _) hp))


open scoped PeriodPair
theorem signed_torsion_wp (L : PeriodPair) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ z ∉ L.lattice, N • z ∈ L.lattice →
      ‖℘[L] z‖ ≤ C * N^2 := by
  obtain ⟨a,b,h⟩ := L
  let L : PeriodPair := ⟨a,b,h⟩
  obtain ⟨D,hD,cov⟩ := hpPeriodDomain (Q484.HeightFull.vectorArchPeriods a b h)
  obtain ⟨δ,hd,sep⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  obtain ⟨C,hc,bd⟩ := signed_double_poles D L.lattice hD ℘[L]
    (fun z _ hz => (L.analyticOnNhd_weierstrassP z hz).continuousAt) (by
      intro p _ hp
      obtain ⟨U,hu,_,he⟩ := rankAnalyticPeriodPole L
      have ht : ContinuousAt (fun z : ℂ => z-p) p := continuousAt_id.sub continuousAt_const
      refine ⟨fun z => U (z-p), (show ContinuousAt U ((fun z : ℂ => z-p) p) by dsimp;rw [sub_self]; exact hu.continuousAt).comp (f := fun z : ℂ => z-p) ht,?_⟩
      have hh : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → U z = ℘[L] z * z^2 :=
        eventually_nhdsWithin_iff.mp he
      filter_upwards [ht.eventually (show ∀ᶠ z in 𝓝 ((fun z : ℂ => z-p) p), z ≠ 0 → U z = ℘[L] z * z^2 by
        dsimp; rwa [sub_self])] with z hz
      intro hne
      have eq : ℘[L] (z-p+p) = ℘[L] (z-p) := L.weierstrassP_add_coe (z-p) ⟨p,hp⟩
      rw [sub_add_cancel] at eq
      rw [hz (sub_ne_zero.mpr hne),← eq,mul_comm])
  let r := min δ 1
  have hr : 0 < r := lt_min hd zero_lt_one
  refine ⟨C/r^2,by positivity,?_⟩
  intro N hn z hz hzN
  obtain ⟨⟨m,n⟩,hk⟩ := cov z
  let w := (m:ℂ)*a + (n:ℂ)*b
  have hw : w ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨m,n,rfl⟩
  have eq : ℘[L] (z+w) = ℘[L] z := L.weierstrassP_add_coe z ⟨_,hw⟩
  change ‖℘[L] z‖ ≤ _
  rw [← eq,show C/r^2*(N:ℝ)^2 = C/(r/N)^2 by rw [div_pow,div_div_eq_mul_div];ring]
  have one : (1:ℝ) ≤ N := by exact_mod_cast hn
  apply bd _ hk _ (by positivity) ((div_le_self hr.le one).trans (min_le_right _ _))
  intro p hp
  have hm : N • (z+w-p) ∈ L.lattice := by
    rw [smul_sub,nsmul_add]
    exact L.lattice.sub_mem (L.lattice.add_mem hzN (L.lattice.toAddSubgroup.nsmul_mem hw N))
      (L.lattice.toAddSubgroup.nsmul_mem hp N)
  have hne : z+w-p ≠ 0 := fun e => hz (show z ∈ L.lattice by
    rw [show z = p-w from eq_sub_of_add_eq (sub_eq_zero.mp e)]
    exact L.lattice.sub_mem hp hw)
  have low : δ ≤ ‖N • (z+w-p)‖ := by
    by_contra! he
    exact sep (Metric.mem_ball.mpr (by rwa [dist_zero_right])) ⟨hm,by
      change N • (z+w-p) ≠ 0
      rw [nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hne⟩
  rw [nsmul_eq_mul,norm_mul,Complex.norm_natCast,mul_comm] at low
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr ((min_le_left _ _).trans low)
#print axioms signed_torsion_wp
end Q484.Height
