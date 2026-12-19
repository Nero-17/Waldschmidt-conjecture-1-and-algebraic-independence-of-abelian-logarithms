import Q484.SignedFull.KatoPointLift33

namespace Q484.Signed
open Q484.Height

variable (p : ℕ) {E : Type*} [AddCommGroup E]

theorem katoPointShift34 (t : katoTateActual28 p E) (i n : ℕ) :
    (p^n : ℕ) • (t.val (i+n)).val = (t.val i).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_smul, ← Nat.add_assoc, t.property (i+n)]
    exact ih

theorem katoPointKernel34 (n : ℕ) (t : katoTateActual28 p E) :
    t ∈ (katoPointProjection33 p E n).ker ↔
      ∃ y : katoTateActual28 p E, (p^n : ℕ) • y = t := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro ht
    have hz : (t.val n).val = 0 :=
      congrArg (fun z : killedBy (p^n) E => z.val) ht
    let y : ∀ i : ℕ, killedBy (p^i) E := fun i =>
      ⟨(t.val (n+i)).val, (katoPointShift34 p t n i).trans hz⟩
    have hy : y ∈ katoTateActual28 p E := by
      intro i
      exact t.property (n+i)
    refine ⟨⟨y,hy⟩, ?_⟩
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change (p^n : ℕ) • (t.val (n+i)).val = (t.val i).val
    rw [Nat.add_comm n i]
    exact katoPointShift34 p t i n
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    apply Subtype.ext
    exact (y.val n).property

theorem katoPointProjectionContinuous34 [TopologicalSpace E] (n : ℕ) :
    Continuous (katoPointProjection33 p E n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem katoPointSeparated34 (x : katoTateActual28 p E)
    (hx : ∀ n : ℕ, ∃ y : katoTateActual28 p E, (p^n : ℕ) • y = x) : x = 0 := by
  apply katoTateDetect28 p E
  intro n
  have h := AddMonoidHom.mem_ker.mp ((katoPointKernel34 p n x).mpr (hx n))
  exact congrArg (fun z : killedBy (p^n) E => z.val) h

#print axioms katoPointKernel34
#print axioms katoPointProjectionContinuous34
#print axioms katoPointSeparated34
end Q484.Signed
