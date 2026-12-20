import Q484.HeightFull.MarkedArchAvoid
import Q484.HeightFull.MarkedArchPerm
import Q484.HeightComplex.BadDual
namespace Q484.HeightFull
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {T : Type} [AddCommGroup T]

theorem markedArchGrid (π : ℂ →+ T) (Λ : ℤ × ℤ →+ ℂ) (onto : Function.Surjective π)
    (hinj : Function.Injective Λ) (exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ {I : Type} [LinearOrder I] [Fintype I] {K : I → Type} [∀ j, Fintype (Labels K j)]
    {N d : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    {B V : Type} [AddCommGroup B] [AddCommGroup V]
    (Q : V) (basis : killedBy N V ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (base : V →+ (I → B))
    (compat : ∀ t i, base (basis.symm t).val i = (β.symm (t.1 i)).val)
    (emb : B →+ T) (hemb : Function.Injective emb)
    (D : ∀ j, K j → B) {δ : ℝ}, δ ≤ 1 →
    Fintype.card (Option (Bool × (Σ j, Labels K j)))*Fintype.card (I ⊕ (Bool × Fin 2)) ≤ N →
    ∃ bad : Finset (Fin d → ZMod N), (∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → ZMod N × ZMod N =>
      x + orbitShiftRow e a ∈ bad).card * ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card ((I ⊕ (Bool × Fin 2)) → ZMod N × ZMod N)) ∧
    ∀ y ∉ bad,
    let pts := combined (base (orbitMarkedPoint Q basis (y ∘ e.symm)))
          (orbitPurePoint β (y ∘ e.symm))
    Good pts (marks D) ∧ ∀ j, archAway π emb (ρ/N) (pts j) ∧
      ∀ k, archAway π emb (ρ/N) (pts j + marks D j k) ∧ archAway π emb (ρ/N) (pts j - marks D j k) := by
  obtain ⟨u,v,C,hu,hu',hv,hv',hC,cu,cv⟩ := period_dual_of_span ω₁ ω₂ span
  let ρ : ℝ := 1 / (16*C+1)
  have hr : 0 < ρ := by unfold ρ; positivity
  refine ⟨ρ,hr,by unfold ρ; exact div_le_self zero_le_one (by linarith),?_⟩
  intro I _ _ K _ N d _ e B V _ _ Q basis β base compat emb hemb D δ hd hN
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 16*C*(ρ/N)*N ≤ 1 := by
    rw [mul_assoc,div_mul_cancel₀ _ hn.ne']
    unfold ρ
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have ker (z : ℂ) (hz : π z = 0) : ∃ k l : ℤ, z = (k:ℝ) • ω₁ + (l:ℝ) • ω₂ := by
    obtain ⟨a,rfl⟩ := (exactness z).mp hz
    exact ⟨a.1,a.2,by simp [period_eq,Complex.real_smul]⟩
  choose q hq using fun j k => onto (emb (marks D j k))
  exact markedArchAvoid e π emb (fun y => combined (base (orbitMarkedPoint Q basis (y ∘ e.symm)))
    (orbitPurePoint β (y ∘ e.symm))) (marks D) q hq ω₁ ω₂ ker u v hu hu' hv hv' hC.le
      (div_pos hr hn) cu cv hd hs hN
      (markedArchPerm e Q basis β base compat π emb hemb Λ onto hinj exactness ω₁ ω₂ period_eq)
#print axioms markedArchGrid
end
end Q484.HeightFull

