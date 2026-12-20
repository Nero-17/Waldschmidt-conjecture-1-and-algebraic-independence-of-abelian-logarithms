import Q484.Katz.Entry77JetTargetDen
import Q484.CrystalFull.JetHeightBaseMap
import Q484.Local.LiftEnvelope
import Q484.Smooth.Principal

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Q484.CrystalFull
open Q484.Local Q484.Smooth
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {F L U Y : Type} [Field F] [NumberField F] [Field L] [Algebra L F] {d : ℕ}

theorem entry77JetTargetEnvelope (v : U → Y → Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : U → Y → MvPolynomial Entry77Vars F) (b s g z J D : ℕ)
    (hb₀ : 0 < b) (hs₀ : 0 < s) (hg₀ : 0 < g) (hz₀ : 0 < z)
    (hd : ∀ u y, (q u y).totalDegree ≤ D)
    (hq : ∀ u y, C (b:F)*q u y ∈ jetIntegral _ (integralClosure ℤ F).toSubring)
    (hs : ∀ j, IsIntegral ℤ ((s:F)*algebraMap L F (a j).scalar))
    (hz : ∀ j i, IsIntegral ℤ ((s:F)*algebraMap L F ((a j).z i)))
    (ht : ∀ j i, IsIntegral ℤ ((s:F)*algebraMap L F ((a j).t i)))
    (hg : ∀ i, IsIntegral ℤ ((g:F)*(algebraMap L F (g₂ i)/2)))
    (hx : ∀ u y, IsIntegral ℤ ((z:F)*(v u y).X))
    (hw : ∀ u y i, IsIntegral ℤ ((z:F)*(v u y).W i))
    (hw' : ∀ u y i, IsIntegral ℤ ((z:F)*(v u y).W' i))
    (hb : ∀ u y i, IsIntegral ℤ ((z:F)*(v u y).B i)) :
    let poly := fun u y => entry77JetTargetPoly (v u y) g₂ a (q u y)
    let den := b*(s*g)^J*J.factorial*z^(D+J*3)
    0 < den ∧
    (∀ u y k, (∑ i,k i) ≤ J → C (den:F)*poly u y k ∈ jetIntegral _ (integralClosure ℤ F).toSubring) ∧
    ∀ archT : ℝ, (∀ (τ : F →+* ℂ) u y k, (∑ i,k i) ≤ J → ∀ m, ‖τ ((poly u y k).coeff m)‖ ≤ archT) →
    jointEnvelope (fun x => ∃ u y k, (∑ i,k i) ≤ J ∧ ∃ m, (poly u y k).coeff m = x)
      (Real.log den + Real.log (max 1 archT)) := by
  intro poly den
  let A := (integralClosure ℤ F).toSubring
  have pos : 0 < den := by
    have hf := Nat.factorial_pos J
    unfold den
    positivity
  have clear (u : U) (y : Y) (k : Fin d → ℕ) (hk : ∑ i,k i ≤ J) :
      C (den:F)*poly u y k ∈ jetIntegral _ A := by
    have h := entry77JetTargetDen A (v u y) g₂ a (q u y) b s g z J (hq u y)
      hs hz ht hg (hx u y) (hw u y) (hw' u y) (hb u y) k hk
    obtain ⟨r,hr⟩ : b*(s*g)^J*J.factorial*z^((q u y).totalDegree+J*3) ∣ den :=
      Nat.mul_dvd_mul_left _ (pow_dvd_pow z (Nat.add_le_add_right (hd u y) _))
    rw [hr,Nat.cast_mul,map_mul,mul_comm (C _),mul_assoc]
    exact (jetIntegral _ A).mul_mem (jetIntegral_C A (jet_nat_mem A r)) h
  refine ⟨pos,clear,?_⟩
  intro archT arch
  apply principal_joint_envelope _ den pos.ne' archT
  · rintro _ ⟨u,y,k,hk,m,rfl⟩
    apply idealClears_natCast
    have hc := clear u y k hk m
    rw [coeff_C_mul] at hc
    exact hc
  · rintro _ ⟨u,y,k,hk,m,rfl⟩ τ
    exact arch τ u y k hk m

theorem entry77JetTargetEnvelope_map [CharZero L]
    (q : U → Y → MvPolynomial Entry77Vars L) (b D : ℕ)
    (hd : ∀ u y, (q u y).totalDegree ≤ D)
    (hq : ∀ u y, C (b:L)*q u y ∈ jetIntegral _ (integralClosure ℤ L).toSubring) :
    let p := fun u y => MvPolynomial.map (algebraMap L F) (q u y)
    (∀ u y, (p u y).totalDegree ≤ D) ∧
    (∀ u y, C (b:F)*p u y ∈ jetIntegral _ (integralClosure ℤ F).toSubring) := by
  intro p
  constructor
  · intro u y
    apply Finset.sup_le
    intro m hm
    have hm' : m ∈ (q u y).support := by
      apply mem_support_iff.mpr
      intro hz
      apply mem_support_iff.mp hm
      simp [p,coeff_map,hz]
    exact (le_totalDegree hm').trans (hd u y)
  intro u y
  have h := jetIntegral_map (algebraMap L F) (hq u y)
  rw [map_mul,map_C,map_natCast] at h
  exact h
#print axioms entry77JetTargetEnvelope
#print axioms entry77JetTargetEnvelope_map
end Q484.Katz
