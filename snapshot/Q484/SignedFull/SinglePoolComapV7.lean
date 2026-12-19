import Q484.SignedFull.SinglePullForms28
import Q484.Stopping.PoolPullback

namespace Q484.Stopping
open Q484.Main Q484.Height Q484.Readout Q484.Crystal
open scoped Classical
variable {A B : Type}

def singlePoolRestrictV7 (s : A → B) : (B → ℤ) →ₗ[ℤ] (A → ℤ) where
  toFun v a := v (s a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singlePoolComapV7 (s : A → B) (C : ℤ → Submodule ℤ (A → ℤ)) (z : ℤ) :
    Submodule ℤ (B → ℤ) :=
  (C z).comap (singlePoolRestrictV7 s)

theorem singlePoolTransferV7 (s : A → B) (r : B → A) (hr : Function.LeftInverse r s)
    (W : Submodule ℤ (A → ℤ)) (V : Submodule ℤ (B → ℤ))
    (hdiag : ∀ x ∈ W, (fun b => x (r b)) ∈ V)
    (P : Finset ℤ) (C : ℤ → Submodule ℤ (A → ℤ))
    (hm : ∀ z ∈ P, ∀ v, z • v ∈ C z)
    (hs : ∀ z ∈ P, W ⊔ C z = ⊤) :
    (∀ z ∈ P, ∀ v, z • v ∈ singlePoolComapV7 s C z) ∧
    (∀ z ∈ P, V ⊔ singlePoolComapV7 s C z = ⊤) ∧
    (∀ z ∈ P, ∀ v ∈ singlePoolComapV7 s C z, (fun a => v (s a)) ∈ C z) := by
  refine ⟨fun z hz v => hm z hz (fun a => v (s a)), ?_, fun _ _ _ hv => hv⟩
  intro z hz
  apply top_unique
  intro v _
  have h : (fun a => v (s a)) ∈ W ⊔ C z := by rw [hs z hz]; trivial
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨_,hdiag x hx,v - (fun b => x (r b)),?_,by abel⟩
  change (fun a => v (s a) - x (r (s a))) ∈ C z
  have hw : (fun a => v (s a) - x (r (s a))) = y := by
    funext a
    rw [hr a, ← show x a + y a = v (s a) from congrFun he a, add_sub_cancel_left]
  rw [hw]
  exact hy

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem singlePoolActualV7 (k : ℕ) (F : Set ((Fin k → Col I J) → ℤ))
    (pool : Finset ℕ)
    (C : ∀ l : ↥pool, Submodule (ZMod l.val) ((Fin k → SingleCol I J) → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val (singlePullForms28 k F)) (C l)) :
    let s := fun a : Fin k → SingleCol I J => selectCol ∘ a
    let P := pool.image (fun l : ℕ => (l : ℤ))
    let D := singlePoolComapV7 s (poolPullback pool C)
    (∀ z ∈ P, ∀ v, z • v ∈ D z) ∧
    (∀ z ∈ P, integralSolutions F ⊔ D z = ⊤) ∧
    (∀ z ∈ P, ∀ v ∈ D z, (fun a => v (s a)) ∈ poolPullback pool C z) := by
  intro s P D
  exact singlePoolTransferV7 s (fun b => collapseCol ∘ b)
    (fun a => funext fun i => collapse_select (a i))
    (integralSolutions (singlePullForms28 k F)) (integralSolutions F)
    (fun x hx => (singlePullIntegral28 k F x).mp hx) P (poolPullback pool C)
    (poolPullback_multiple pool C)
    (poolPullback_sup pool C (singlePullForms28 k F) _ (fun _ hv => hv) hc)

#print axioms singlePoolActualV7
end Q484.Stopping
