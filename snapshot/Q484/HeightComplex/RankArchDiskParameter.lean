import Q484.HeightComplex.RankArchDiskSubgroup
import Q484.HeightDisk.LongGroupEquiv

namespace Q484.Height
open Q484.HeightDisk
variable {G B : Type*} [AddCommGroup G] [AddCommGroup B]
  {K : Type} [NormedField K] [IsUltrametricDist K] {p N : ℕ}
  {π : G →+ B} {D : AddSubgroup B} {g : G}

theorem rankArchParameterSurjective (p : ℕ) (hN : ‖(N : K)‖ = 1) :
    Function.Surjective (fun u : parameterDisk p K => N • u) := by
  intro u
  have hn : (N : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hN]; exact one_ne_zero)
  have hd : u.val / (N : K) ∈ parameterDisk p K := by
    change ‖u.val / (N : K)‖ ≤ ((p:ℝ)^6)⁻¹
    rw [norm_div,hN,div_one]
    exact u.property
  refine ⟨⟨_,hd⟩,Subtype.ext ?_⟩
  change N • (u.val / (N : K)) = u.val
  rw [nsmul_eq_mul,mul_div_cancel₀ _ hn]

theorem rankArchDiskSurjective (e : parameterDisk p K ≃+ D) (hN : ‖(N : K)‖ = 1) :
    Function.Surjective (fun b : D => N • b) := by
  intro b
  obtain ⟨u,hu⟩ := rankArchParameterSurjective p hN (e.symm b)
  change N • u = e.symm b at hu
  refine ⟨e u,?_⟩
  change N • e u = b
  rw [← map_nsmul,hu,e.apply_symm_apply]

theorem rankArchDisk_split_parameter (e : parameterDisk p K ≃+ D) (hN : ‖(N : K)‖ = 1)
    (hg : g ∈ rankArchDiskSubgroup π D N) :
    ∃ a : B, ∃ u : parameterDisk p K, N • a = 0 ∧ π g = a + (e u).val := by
  obtain ⟨a,c,ha,hc,eq⟩ := rankArchDisk_split_surjective (rankArchDiskSurjective e hN) hg
  exact ⟨a,e.symm ⟨c,hc⟩,ha,by rw [e.apply_symm_apply]; exact eq⟩

theorem rankArchDisk_split_coprime [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : parameterDisk p K ≃+ D) (cop : ¬ p ∣ N)
    (hg : g ∈ rankArchDiskSubgroup π D N) :
    ∃ a : B, ∃ u : parameterDisk p K, N • a = 0 ∧ π g = a + (e u).val ∧
      (π g ∉ D → a ≠ 0) := by
  have hN : ‖(N : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N,norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
  obtain ⟨a,u,ha,eq⟩ := rankArchDisk_split_parameter e hN hg
  refine ⟨a,u,ha,eq,fun hn hz => hn ?_⟩
  rw [eq,hz,zero_add]
  exact (e u).property

#print axioms rankArchDisk_split_parameter
#print axioms rankArchDisk_split_coprime
end Q484.Height

