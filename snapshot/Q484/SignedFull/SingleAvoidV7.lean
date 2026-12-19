import Q484.SignedFull.SinglePoolComapV7
import Q484.SignedFull.SingleZeroExtendV7
import Q484.SignedFull.SingleSamplingV7

namespace Q484.Stopping
open Q484.Main Q484.Scales Q484.Height Q484.Readout Q484.Crystal
open scoped Classical
set_option maxHeartbeats 3000000

theorem singleAvoidV7 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (k : ℕ) (F : Set ((Fin k → Col I J) → ℤ))
    (e : Fin k → SingleCol I J) (h : (Fin k → Col I J) → ℂ)
    (P : Finset ℕ) (q b d r j : ℕ) :
    let L := ∏ l ∈ P, l
    let pool := primeInts P
    let x := fun a : Fin k → SingleCol I J => h (selectCol ∘ a)
    (∀ C : ℤ → Submodule ℤ ((Fin k → Col I J) → ℤ),
      (∀ l ∈ pool, ∀ v, l • v ∈ C l) → (∀ l ∈ pool, integralSolutions F ⊔ C l = ⊤) →
      ∀ n : ℤ, 0 < n → ∀ a : (Fin k → Col I J) → ℤ, a ≠ 0 → (∀ i, |a i| < n) →
      (∀ v : (Fin k → Col I J) → ℤ, (q : ℤ) ∣ v (selectCol ∘ e) →
        (∀ l ∈ pool, v ∈ C l) → n ∣ ∑ i, a i * v i) →
      ‖(n : ℂ) * x e / L‖ * radius d (level b d r) j (x e) ≤ ‖integralForm ℂ a h‖) →
    ∀ C : ℤ → Submodule ℤ ((Fin k → SingleCol I J) → ℤ),
      (∀ l ∈ pool, ∀ v, l • v ∈ C l) →
      (∀ l ∈ pool, integralSolutions (singlePullForms28 k F) ⊔ C l = ⊤) →
      ∀ n : ℤ, 0 < n → ∀ a : (Fin k → SingleCol I J) → ℤ, a ≠ 0 → (∀ i, |a i| < n) →
      (∀ v : (Fin k → SingleCol I J) → ℤ, (q : ℤ) ∣ v e →
        (∀ l ∈ pool, v ∈ C l) → n ∣ ∑ i, a i * v i) →
      ‖(n : ℂ) * x e / L‖ * radius d (level b d r) j (x e) ≤ ‖integralForm ℂ a x‖ := by
  intro L pool x ha C hm hs n hn
  let s := fun a : Fin k → SingleCol I J => selectCol ∘ a
  let t := fun a : Fin k → Col I J => collapseCol ∘ a
  have ht : Function.LeftInverse t s := fun a => funext fun i => collapse_select (a i)
  obtain ⟨hm',hs',hc⟩ := singlePoolTransferV7 s t ht
    (integralSolutions (singlePullForms28 k F)) (integralSolutions F)
    (fun y hy => (singlePullIntegral28 k F y).mp hy) pool C hm hs
  exact singleZeroExtendV7 s t ht e h C (singlePoolComapV7 s C) pool hc q n hn
    (‖(n : ℂ) * x e / L‖ * radius d (level b d r) j (x e)) (ha _ hm' hs' n hn)

#print axioms singleAvoidV7
end Q484.Stopping
