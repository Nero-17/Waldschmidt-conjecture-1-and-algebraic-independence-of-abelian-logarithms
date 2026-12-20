import Q484.SingleCrystal.ManyPairAxisAut
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper
theorem manyPairAxisFamily {S V Γ : Type} [Fintype S] [DecidableEq S] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Letter S) (ρ : Γ → CoordinateAut (Letter S) N)
    {G : V → Option S → Type} [∀ v i, AddCommGroup (G v i)]
    (Rel : V → Equiv.Perm (Multiplicative (Fin d → ZMod N)) → Prop)
    (hw : ∀ v, ∃ t r : ∀ i, (ZMod N × ZMod N) ≃+ G v i, Rel v (manyPairAxisPerm h N t r)) :
    ∃ (shift : V → Equiv.Perm (Multiplicative (Fin d → ZMod N))) (δ : V → CoordinateAut (Letter S) N),
      (∀ v, Rel v (shift v)) ∧
      ∀ v g (y : Fin d → ZMod N), (curveBoxTransport (manyNodeBoxMatrix N h (ρ g * δ v)).val
        (manyNodeBoxMatrix N h (ρ g * δ v)).isUnit).toEquiv y =
      (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
        (shift v (Multiplicative.ofAdd y)).toAdd := by
  choose t r hrel using hw
  exact ⟨fun v => manyPairAxisPerm h N (t v) (r v),
    fun v => manyPairAxisAut h N (t v) (r v), hrel,
    fun v g y => manyPairAxisAut_mul h N (t v) (r v) (ρ g) y⟩
#print axioms manyPairAxisFamily
end Q484.JointCrystal
