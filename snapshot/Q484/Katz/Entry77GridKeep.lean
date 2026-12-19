import Q484.Katz.Entry77GridLinked
import Q484.Katz.Entry77GridBasisColumn
namespace Q484.Katz
open Q484.CrystalFull Q484.JointCrystal Q484.Height Q484.Height.ComplexFactor
open Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2400000
variable {d N : ℕ} [NeZero N] (h : Fin d ≃ Letter Unit)

theorem entry77GridKeep {G₀ G₁ T : Type} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup T]
    (v₀ : killedBy N G₀ ≃+ killedBy N T) (v₁ : killedBy N G₁ ≃+ killedBy N T)
    (a₀ : Fin 2 → ((Fin 2 → ZMod N) ≃ killedBy N G₀))
    (a₁ : Fin 2 → ((Fin 2 → ZMod N) ≃ killedBy N G₁))
    (z₀ : ∀ i, a₀ i 0 = 0) (z₁ : ∀ i, a₁ i 0 = 0)
    (x : Multiplicative (Fin (d+1) → ZMod N)) (hx : x.toAdd ∉ entry77GridSmall h N) :
    (entry77GridTurn h v₀ v₁ a₀ a₁ x).toAdd ∉ entry77GridSmall h N := by
  have hs := entry77GridShift_spec h (fun j => (a₁ j).trans v₁.toEquiv)
      (fun j => (a₀ j).trans v₀.toEquiv) x
  intro bad
  obtain ⟨_,i,hi⟩ := Finset.mem_filter.mp bad
  have hz : entry77GridColumn h (entry77GridTurn h v₀ v₁ a₀ a₁ x).toAdd i = 0 := funext hi
  obtain ⟨r,hr⟩ := entry77GridSmall_keep h N hx i
  apply hr
  suffices he : entry77GridColumn h x.toAdd i = 0 from congrFun he r
  rcases i with ⟨_|⟨⟩,j⟩
  · exact (hs.2.1 j).symm.trans hz
  · have he : v₀ (a₀ j (entry77GridColumn h (entry77GridTurn h v₀ v₁ a₀ a₁ x).toAdd (some (),j))) =
        v₁ (a₁ j (entry77GridColumn h x.toAdd (some (),j))) := hs.2.2 j
    rw [hz,z₀,map_zero] at he
    exact (a₁ j).injective (v₁.injective (he.symm.trans (by rw [z₁,map_zero])))

theorem entry77GridDivided_ne (Λ : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ)
    (t : Fin 2 → ZMod N) (ht : t ≠ 0) (a : ℤ × ℤ) :
    Λ a ≠ (N : ℚ)⁻¹ • Λ ((t 0).val,(t 1).val) := by
  intro he
  have hn : (N:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have eq : N • a = (((t 0).val : ℤ),((t 1).val : ℤ)) := by
    apply inj
    rw [map_nsmul,he,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ hn,one_smul]
  apply ht
  funext i
  fin_cases i
  · have e := congrArg (fun z : ℤ × ℤ => (z.1 : ZMod N)) eq
    simpa [nsmul_eq_mul] using e.symm
  · have e := congrArg (fun z : ℤ × ℤ => (z.2 : ZMod N)) eq
    simpa [nsmul_eq_mul] using e.symm

theorem entry77GridKeep_regular (U : Q484.CrystalFull.Frame ℂ)
    (V : Unit → Q484.CrystalFull.Frame ℂ)
    (E : Entry77Axes → EllipticChart Entry77Labels)
    (Λ : Entry77Axes → ℤ × ℤ →+ ℂ)
    (inj : ∀ i, Function.Injective (Λ i))
    (ha : ∀ i, Λ i (1,0) = 2 * Real.pi * Complex.I * (i.1.elim U V)⁻¹ 0 0)
    (hb : ∀ i, Λ i (0,1) = 2 * Real.pi * Complex.I * (i.1.elim U V)⁻¹ 0 1)
    (zero : ∀ i z, (E i).S z = 0 → ∃ a, Λ i a = z)
    (x : Multiplicative (Fin (d+1) → ZMod N)) (hx : x.toAdd ∉ entry77GridSmall h N) :
    let f := periodForms (manyPairIndex h) (manyPairPeriod h U V) (fun _ => false)
    ∀ i, (E i).S (f.z i (entry77GridArg x)) ≠ 0 := by
  intro f i hi
  obtain ⟨a,ha'⟩ := zero i _ hi
  have hz := (entry77GridShiftColumn h U V x i).1.trans
    (entry77GridDivided _ (Λ i) (ha i) (hb i) _)
  apply entry77GridDivided_ne (Λ i) (inj i) (entry77GridColumn h x.toAdd i) _ a (ha'.trans hz)
  intro ht
  obtain ⟨r,hr⟩ := entry77GridSmall_keep h N hx i
  exact hr (congrFun ht r)
#print axioms entry77GridKeep
#print axioms entry77GridKeep_regular
end Q484.Katz
