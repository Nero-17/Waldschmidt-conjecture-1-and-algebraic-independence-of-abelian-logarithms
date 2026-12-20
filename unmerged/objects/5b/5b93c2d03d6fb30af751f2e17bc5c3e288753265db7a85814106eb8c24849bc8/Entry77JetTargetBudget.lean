import Q484.Katz.Entry77JetTargetArch
import Q484.Katz.Entry77JetTargetEnvelope
import Q484.Katz.Entry77JetTargetDegreeExact
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Signed.Direct MvPolynomial
open Q484.HeightGrid Q484.Smooth Q484.Local Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {F L U Y : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra L F] {d : ℕ}
theorem entry77JetTargetBudget (v : Y → Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : U → MvPolynomial Entry77Vars L) (B J D : ℕ) {A G H : ℝ}
    (hA : 0 ≤ A) (hG : 0 ≤ G) (hH : 0 ≤ H) (hB : 1 ≤ B)
    (hd : ∀ u, (q u).totalDegree ≤ D)
    (hq : ∀ (ψ : L →+* ℂ) u, simplexMass (MvPolynomial.map ψ (q u)) ≤ H)
    (hs : ∀ (ψ : L →+* ℂ) j, ‖ψ (a j).scalar‖ ≤ A)
    (hz : ∀ (ψ : L →+* ℂ) j i, ‖ψ ((a j).z i)‖ ≤ A)
    (ht : ∀ (ψ : L →+* ℂ) j i, ‖ψ ((a j).t i)‖ ≤ A)
    (hg : ∀ (ψ : L →+* ℂ) i, ‖ψ (g₂ i)‖ ≤ G)
    (hx : ∀ (σ : F →+* ℂ) y, ‖σ (v y).X‖ ≤ (B:ℝ))
    (hw : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W i)‖ ≤ (B:ℝ))
    (hw' : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).W' i)‖ ≤ (B:ℝ))
    (hb : ∀ (σ : F →+* ℂ) y i, ‖σ ((v y).B i)‖ ≤ (B:ℝ))
    (b s g z : ℕ)
    (hb₀ : 0 < b) (hs₀ : 0 < s) (hg₀ : 0 < g) (hz₀ : 0 < z)
    (hqI : ∀ u, C (b:L)*q u ∈ jetIntegral _ (integralClosure ℤ L).toSubring)
    (hsI : ∀ j, IsIntegral ℤ ((s:F)*algebraMap L F (a j).scalar))
    (hzI : ∀ j i, IsIntegral ℤ ((s:F)*algebraMap L F ((a j).z i)))
    (htI : ∀ j i, IsIntegral ℤ ((s:F)*algebraMap L F ((a j).t i)))
    (hgI : ∀ i, IsIntegral ℤ ((g:F)*(algebraMap L F (g₂ i)/2)))
    (hxI : ∀ y, IsIntegral ℤ ((z:F)*(v y).X))
    (hwI : ∀ y i, IsIntegral ℤ ((z:F)*(v y).W i))
    (hw'I : ∀ y i, IsIntegral ℤ ((z:F)*(v y).W' i))
    (hbI : ∀ y i, IsIntegral ℤ ((z:F)*(v y).B i)) :
    let archT := (((d:ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A)) * ((D+J*3:ℕ):ℝ)))^J * H *
        (B:ℝ)^(D+J*3)
    let poly := fun u y => entry77JetTargetPoly (v y) g₂ a (MvPolynomial.map (algebraMap L F) (q u))
    let den := b*(s*g)^J*J.factorial*z^(D+J*3)
    0 ≤ archT ∧
    (∀ u y k, (∑ i,k i) ≤ J → (poly u y k).totalDegree ≤ J) ∧
    (∀ (τ : F →+* ℂ) u y k, (∑ i,k i) ≤ J → ∀ m, ‖τ ((poly u y k).coeff m)‖ ≤ archT) ∧
    jointEnvelope (fun x => ∃ u y k, (∑ i,k i) ≤ J ∧ ∃ m, (poly u y k).coeff m = x)
      (Real.log den + Real.log (max 1 archT)) := by
  intro archT poly den
  obtain ⟨pos,arch⟩ := entry77JetTargetArch v g₂ a q B J D hA hG hH hB hd hq hs hz ht hg hx hw hw' hb
  obtain ⟨deg,integ⟩ := entry77JetTargetEnvelope_map (F:=F) (fun u (_ : Y) => q u)
    b D (fun u _ => hd u) (fun u _ => hqI u)
  obtain ⟨_,_,env⟩ := entry77JetTargetEnvelope (fun (_ : U) y => v y) g₂ a
    (fun u _ => MvPolynomial.map (algebraMap L F) (q u)) b s g z J D hb₀ hs₀ hg₀ hz₀ deg integ
    hsI hzI htI hgI (fun _ => hxI) (fun _ => hwI) (fun _ => hw'I) (fun _ => hbI)
  exact ⟨pos,fun u y k hk => (entry77JetTargetPoly_degree (v y) g₂ a
    (MvPolynomial.map (algebraMap L F) (q u)) k).trans hk,arch,env archT arch⟩
#print axioms entry77JetTargetBudget
end Q484.Katz
