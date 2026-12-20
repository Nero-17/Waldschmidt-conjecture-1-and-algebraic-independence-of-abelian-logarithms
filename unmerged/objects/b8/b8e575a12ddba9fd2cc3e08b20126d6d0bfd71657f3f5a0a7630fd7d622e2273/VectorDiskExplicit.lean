import Q484.HeightFull.VectorDiskDivision
import Q484.HeightFull.VectorDiskLift
import Q484.HeightFull.LongDivisionExplicit
namespace Q484.HeightDisk
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
variable {G E V : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup V] [Module ℚ V]
set_option maxHeartbeats 1200000

theorem vectorDiskExplicit (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : E →+ G)
    (surj : Function.Surjective π) (ker : π.ker ≃+ V)
    (b : E → K) (ζ : parameterDisk p K → K) (ζ₀ : ζ 0 = 0)
    (slope : G → G → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - slope (π P) (π Q))
    (zlaw : ∀ u v, ζ (u+v) = ζ u + ζ v + slope (e u).val (e v).val)
    (N : ℕ) (cop : ¬ p ∣ N) (Y P : E) (m : ℕ)
    (div : N • Y = m • P) (r : parameterDisk p K)
    (hr : π P = (e r).val) (outside : π Y ∉ H)
    (small : ‖b P + ζ r‖ ≤ ((p:ℝ)^6)⁻¹) :
    let q := longDivisionParam p N cop r m
    let v := (m:K)*(b P + ζ r)/(N:K)
    ‖q.val‖ ≤ ‖r.val‖ ∧ ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧
    ∃! R : E, N • R = 0 ∧ π R ≠ 0 ∧ π Y = π R + (e q).val ∧
      b Y = b R + v - ζ q - slope (π R) (e q).val := by
  intro q v
  have pos : 0 < N := Nat.pos_of_ne_zero (fun h => cop (h ▸ dvd_zero p))
  have eq : N • π Y = m • (e r).val := by rw [← map_nsmul,div,map_nsmul,hr]
  obtain ⟨_,hq,kill,nz,_⟩ := longDivisionExplicit p N cop r H e m (π Y) eq outside
  obtain ⟨R,⟨pr,tr⟩,uniq⟩ := vectorDiskLift π surj ker N pos _ kill
  have py : π Y = π R + (e q).val := by rw [pr]; exact (sub_add_cancel _ _).symm
  have hd : π (Y-R) = (e q).val := by rw [map_sub,py,add_sub_cancel_left]
  obtain ⟨w,hw,ew,bw⟩ := vectorDiskDivision p H e π b ζ ζ₀ slope law zlaw N cop R Y P m tr div q r hd hr small
  have ev : v = w := (div_eq_iff (Nat.cast_ne_zero.mpr pos.ne')).mpr (by rw [mul_comm w,ew])
  rw [ev]
  refine ⟨hq,hw,R,⟨tr,by rw [pr]; exact nz,py,bw⟩,?_⟩
  rintro U ⟨tu,_,pu,_⟩
  apply uniq U
  exact ⟨by rw [pu]; exact (add_sub_cancel_right _ _).symm,tu⟩
#print axioms vectorDiskExplicit
end Q484.HeightDisk
