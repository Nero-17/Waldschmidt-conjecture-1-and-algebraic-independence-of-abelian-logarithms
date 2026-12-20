import Q484.Katz.Entry77GridShift
import Q484.Katz.Entry77GridSmall
import Q484.CrystalFull.JetLabelLift
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal Q484.Height Q484.Height.ComplexFactor
open scoped Classical
noncomputable section
variable {d N : ℕ} [NeZero N] (h : Fin d ≃ Letter Unit)
local notation "Pt" => Multiplicative (Fin (d+1) → ZMod N)
local notation "Pair" => Fin 2 → ZMod N
variable {G₀ G₁ T : Type} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup T]
    (v₀ : killedBy N G₀ ≃+ killedBy N T) (v₁ : killedBy N G₁ ≃+ killedBy N T)
    (a₀ : Fin 2 → ((Pair) ≃ killedBy N G₀)) (a₁ : Fin 2 → ((Pair) ≃ killedBy N G₁))

def entry77GridTurn (v₀ : killedBy N G₀ ≃+ killedBy N T) (v₁ : killedBy N G₁ ≃+ killedBy N T)
    (a₀ : Fin 2 → ((Pair) ≃ killedBy N G₀)) (a₁ : Fin 2 → ((Pair) ≃ killedBy N G₁)) : Equiv.Perm (Pt) :=
  entry77GridShift h (fun i => (a₁ i).trans v₁.toEquiv) (fun i => (a₀ i).trans v₀.toEquiv)

include v₀ v₁ a₀ a₁ in
theorem entry77GridLinked (z₁ : ∀ i, a₁ i 0 = 0)
    (x : Pt) (hx : x.toAdd ∉ entry77GridSmall h N) :
    let y := entry77GridTurn h v₀ v₁ a₀ a₁ x
    ∃ t : Fin 2 → T, (∀ i, N • t i = 0) ∧ (∀ i, t i ≠ 0) ∧
      (∀ i, jetLabelPoint v₀ (t i) = (a₀ i (entry77GridColumn h y.toAdd (some (),i))).val) ∧
      (∀ i, jetLabelPoint v₁ (t i) = (a₁ i (entry77GridColumn h x.toAdd (some (),i))).val) := by
  intro y
  let a := fun i => a₁ i (entry77GridColumn h x.toAdd (some (),i))
  let t := fun i => (v₁ (a i)).val
  have ht (i) : N • t i = 0 := (v₁ (a i)).property
  have eq (i) : v₀ (a₀ i (entry77GridColumn h y.toAdd (some (),i))) = v₁ (a i) :=
    (entry77GridShift_spec h (fun j => (a₁ j).trans v₁.toEquiv)
      (fun j => (a₀ j).trans v₀.toEquiv) x).2.2 i
  refine ⟨t,ht,?_,?_,?_⟩
  · intro i hi
    have zero : v₁ (a i) = 0 := Subtype.ext hi
    have az := v₁.injective (zero.trans (map_zero v₁).symm)
    have col := (a₁ i).injective (az.trans (z₁ i).symm)
    obtain ⟨r,hr⟩ := entry77GridSmall_keep h N hx (some (),i)
    exact hr (congrFun col r)
  · intro i
    rw [jetLabelPoint_val _ _ (ht i)]
    change (v₀.symm (v₁ (a i))).val = _
    rw [← eq i,AddEquiv.symm_apply_apply]
  · intro i
    rw [jetLabelPoint_val _ _ (ht i)]
    change (v₁.symm (v₁ (a i))).val = _
    rw [AddEquiv.symm_apply_apply]
#print axioms entry77GridLinked
end
end Q484.Katz

#print Q484.Katz.entry77GridLinked
