import Q484.HeightFull.RankFineLimitLinear
import Q484.HeightFull.RankFineOpen
import Q484.HeightFull.LocalLog

namespace Q484.Height
open Filter Topology

theorem rankFineLimitKernel {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X] (e : ℚ_[p] → X) (f : X →+ ℚ_[p]) (hf : Continuous f)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, f (e u) = u) :
    ∃ a : ℕ, ∀ y : rankFineLimit p X,
      (rankFineLimitLinear p X f hf y = 0 ↔ p^a • y = 0) ∧
      (rankFineLimitLinear p X f hf y = 0 ↔ ∃ b : ℕ, p^b • y = 0) := by
  obtain ⟨H,_,fin,chart⟩ := rankFineOpen e f he hl
  let L := rankFineLimitLinear p X f hf
  let ι := rankFineLimitMap p X
  have index : (H.map ι).index ≠ 0 :=
    Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (H.index_map_dvd (rankFineLimitSurjective p X))
      (Nat.pos_of_ne_zero fin.index_ne_zero))
  have inj : Set.InjOn L (H.map ι) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg ι (chart hx hy eq)
  obtain ⟨a,ha⟩ := local_log_kernel_bound L (H.map ι) index inj
  refine ⟨a,fun y => ?_⟩
  have kill : L y = 0 → p^a • y = 0 := by
    intro h
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using ha y h
  have back (b : ℕ) (h : p^b • y = 0) : L y = 0 := by
    have eq := congrArg L h
    rw [map_nsmul,map_zero,nsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left
      (Nat.cast_ne_zero.mpr (pow_ne_zero b (Fact.out : p.Prime).ne_zero))
  exact ⟨⟨kill,back a⟩,⟨fun h => ⟨a,kill h⟩,fun ⟨b,h⟩ => back b h⟩⟩

theorem rankFineLimitKernelTorsion {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    [TotallySeparatedSpace X] (e : ℚ_[p] → X) (f : X →+ ℚ_[p]) (hf : Continuous f)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, f (e u) = u)
    (y : rankFineLimit p X) :
    rankFineLimitLinear p X f hf y = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ n • y = 0 := by
  obtain ⟨a,ha⟩ := rankFineLimitKernel e f hf he hl
  constructor
  · intro h
    exact ⟨p^a,pow_ne_zero a (Fact.out : p.Prime).ne_zero,(ha y).1.mp h⟩
  · rintro ⟨n,hn,hy⟩
    have eq := congrArg (rankFineLimitLinear p X f hf) hy
    rw [map_nsmul,map_zero,nsmul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr hn)
end Q484.Height
#print axioms Q484.Height.rankFineLimitKernelTorsion
#print axioms Q484.Height.rankFineLimitKernel
