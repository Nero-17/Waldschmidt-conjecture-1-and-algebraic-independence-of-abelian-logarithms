import Q484.Crystal.ExceptionNeroGateDouble
import Q484.Crystal.ExceptionNeroGateFlat

namespace Q484.Crystal.NeroFirstCopy
noncomputable section

variable {I J G L : Type} {k : ℕ} [Field L]
    (w : J → Fin k → I × Fin 4) (w₀ : L)
    (Φ M : J → (Fin k → Fin 2) → L)
    (B : G → I × Fin 4 → Matrix (Fin 2) (Fin 2) L)

def doubleFlatKernel (r : Fin k → Fin 2) (j : J) (a : Fin k → Fin 2) (g : G) : L :=
  ∏ t, B g (w j t) (a t) (r t)

theorem doubleFlatMem (W : Submodule L (G → L))
    (hΦ : ∀ j r, (fun g => neroGateFlatRead (w j) (Φ j) (B g) r) ∈ W)
    (hM : ∀ j r, (fun g => neroGateFlatRead (w j) (M j) (B g) r) ∈ W)
    (p : Bool × J) (r : Fin k → Fin 2) :
    (fun g => neroGateFlatRead (doubleWord w p) (doubleRow w₀ Φ M p) (B g) r) ∈ W := by
  change doubleColumn w₀ Φ M (doubleFlatKernel w B r) p ∈ W
  rcases p with ⟨b,j⟩
  cases b
  · rw [(doubleColumns w₀ Φ M (doubleFlatKernel w B r) j).1]
    exact W.smul_mem _ (W.add_mem (hΦ j r) (hM j r))
  · rw [(doubleColumns w₀ Φ M (doubleFlatKernel w B r) j).2]
    exact W.smul_mem _ (W.sub_mem (hΦ j r) (hM j r))

variable [CharZero L]

theorem doubleFlatRecover (hw : w₀ ≠ 0) (j : J) (r : Fin k → Fin 2) :
    (fun g => neroGateFlatRead (w j) (Φ j) (B g) r) =
      (fun g => neroGateFlatRead (w j) (doubleRow w₀ Φ M (false,j)) (B g) r) +
      w₀ • (fun g => neroGateFlatRead (w j) (doubleRow w₀ Φ M (true,j)) (B g) r) ∧
    (fun g => neroGateFlatRead (w j) (M j) (B g) r) =
      (fun g => neroGateFlatRead (w j) (doubleRow w₀ Φ M (false,j)) (B g) r) -
      w₀ • (fun g => neroGateFlatRead (w j) (doubleRow w₀ Φ M (true,j)) (B g) r) :=
  doubleRecover w₀ Φ M (doubleFlatKernel w B r) hw j

def flatFamily (x : J × (Fin k → Fin 2)) (g : G) : L :=
  neroGateFlatRead (w x.1) (Φ x.1) (B g) x.2

theorem doubleFlatSpan (hw : w₀ ≠ 0) :
    Submodule.span L (Set.range (flatFamily w Φ B) ∪ Set.range (flatFamily w M B)) =
      Submodule.span L (Set.range (flatFamily (doubleWord w) (doubleRow w₀ Φ M) B)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    let W := Submodule.span L (Set.range (flatFamily (doubleWord w) (doubleRow w₀ Φ M) B))
    have mem (b : Bool) (j : J) (r : Fin k → Fin 2) :
        (fun g => neroGateFlatRead (w j) (doubleRow w₀ Φ M (b,j)) (B g) r) ∈ W :=
      Submodule.subset_span ⟨((b,j),r),rfl⟩
    rintro _ (⟨⟨j,r⟩,rfl⟩ | ⟨⟨j,r⟩,rfl⟩)
    · change (fun g => neroGateFlatRead (w j) (Φ j) (B g) r) ∈ W
      rw [(doubleFlatRecover w w₀ Φ M B hw j r).1]
      exact W.add_mem (mem false j r) (W.smul_mem _ (mem true j r))
    · change (fun g => neroGateFlatRead (w j) (M j) (B g) r) ∈ W
      rw [(doubleFlatRecover w w₀ Φ M B hw j r).2]
      exact W.sub_mem (mem false j r) (W.smul_mem _ (mem true j r))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,r⟩,rfl⟩
    exact doubleFlatMem w w₀ Φ M B _
      (fun j a => Submodule.subset_span (Or.inl ⟨(j,a),rfl⟩))
      (fun j a => Submodule.subset_span (Or.inr ⟨(j,a),rfl⟩)) p r

#print axioms doubleFlatMem
#print axioms doubleFlatRecover
#print axioms doubleFlatSpan
end
end Q484.Crystal.NeroFirstCopy
