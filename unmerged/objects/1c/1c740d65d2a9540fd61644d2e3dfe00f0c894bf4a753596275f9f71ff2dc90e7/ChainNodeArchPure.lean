import Q484.SingleCrystal.ChainNodeArchMarked
import Q484.SingleCrystal.ChainNodeArchBlock
import Q484.HeightFull.MarkedArchCurveX
import Q484.HeightFull.MarkedArchVecUniform
open Filter Topology
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Finset
open scoped Classical
set_option maxHeartbeats 1800000

theorem chainNodeArchPure {T G : Type} [AddCommGroup G] [AddCommGroup T] 
    (π : ℂ →+ T) (Λ quasi : ℤ × ℤ →+ ℂ) (onto : Function.Surjective π)
    (hinj : Function.Injective Λ) (exactness : ∀ w, π w = 0 ↔ ∃ a, Λ a = w)
    (ω₁ ω₂ : ℂ) (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂)
    (P : FW.Periods) (eqP : ∀ k, Λ k = FW.period P k)
    (expV : ℂ × ℂ →+ G) (sectionV : T → G) (inc : ℂ →+ G) (ζ : ℂ → ℂ)
    (ch : ∀ a b, π a ≠ 0 → expV (a,b + ζ a) = sectionV (π a) + inc b)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ k, expV (Λ k,quasi k) = 0)
    (proj : ∀ a b, expV (a,b) = 0 → π a = 0)
     (reg : ∀ p, π p ≠ 0 → ContinuousAt ζ p)
    (pole : ∀ p, π p = 0 → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)*ζ z = g z)
    (K : Set ℂ) (hK : IsCompact K) (cover : ∀ t, ∃ z ∈ K, π z = t)
    (S U : ℂ → ℂ) (h : SigmaPeriods S Λ quasi) (hu : Continuous U)
    (hz : ∀ z, S z = 0 → π z = 0) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ {B : Type} [AddCommGroup B] {N : ℕ} [NeZero N]
    {F R : Type} [Field F] (τ : F →+* ℂ) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (emb : B →+ T) (_ : Function.Injective emb) (X : B → F)
    (_ : ∀ b z, b ≠ 0 → π z = emb b → S z ≠ 0 → τ (X b) = U z / S z ^ 2)
    (valid : R → Prop) (pt : R → B) (V : R → F),
    (∀ r, valid r → pt r ≠ 0 → N • (sectionV (emb (pt r)) + inc (τ (V r))) = 0) →
    ArchRowGrid τ β X (fun j : Empty => j.elim) valid pt V (fun _ j => j.elim) C L 1 1 := by
  obtain ⟨ρ,C,L,hρ,hρ',hC,hL,grid⟩ := chainNodeArchVector (J:=Empty)
    π Λ quasi onto hinj exactness ω₁ ω₂ period_eq span P eqP expV sectionV inc ζ ch vertical
    periodV proj 0 0 reg pole K hK cover S U h hu hz
  refine ⟨C,L,hC,hL,?_⟩
  intro B _ N _ F R _ τ β emb hemb X eq valid pt V row x e
  obtain ⟨bad,hb,safe⟩ := grid β emb hemb (fun b => τ (X b)) eq (fun j => j.elim) x e
  refine ⟨bad,by simpa using hb,?_⟩
  intro digit hd r hr hpt
  obtain ⟨vec,_,hx⟩ := safe digit hd
  have hh := row r hr
  rw [hpt] at hh
  exact ⟨vec 0 (Nat.zero_le _) _ (by rw [zero_smul]; exact hh hx.1),fun j => j.elim,hx⟩
#print axioms chainNodeArchPure
end Q484.JointCrystal

