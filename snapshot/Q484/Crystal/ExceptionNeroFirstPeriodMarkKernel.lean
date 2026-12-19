import Q484.Crystal.ExceptionNeroFirstPeriodKill

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height Q484.MixedSlots WeierstrassCurve.Affine

theorem firstPeriodMarkKernel {G P Q R : Type} [AddCommGroup G] [AddCommGroup P]
    [AddCommGroup Q] [AddCommGroup R]
    (r : G →+ P) (src : P ≃+ R) (β : R →+ R) (q : P →+ Q)
    (H : AddSubgroup G) (hq : q.ker = H.map r)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (onto : ∀ y : R, 4900 • y = 0 → ∃ x : G, 4900 • x = 0 ∧ src (r x) = y)
    (kill : ∀ y, β y = 0 → 4900 • y = 0) :
    q.ker = (β.comp src.toAddMonoidHom).ker := by
  rw [hq]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((hH x).mp hx).2
  · intro hz
    change β (src z) = 0 at hz
    obtain ⟨x,hx,he⟩ := onto (src z) (kill _ hz)
    exact ⟨x,(hH x).mpr ⟨hx,by rw [he,hz]⟩,src.injective he⟩

theorem firstPeriodMarkKernelNative {G P Q R : Type} [AddCommGroup G] [AddCommGroup P]
    [AddCommGroup Q] [AddCommGroup R]
    (r : G →+ P) (src : P ≃+ R) (β : R →+ R) (q : P →+ Q)
    (H : AddSubgroup G) (hq : q.ker = H.map r)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 R, ∀ x, (e x).val = src (r x.val))
    (kill : ∀ y, β y = 0 → 4900 • y = 0) :
    q.ker = (β.comp src.toAddMonoidHom).ker := by
  refine firstPeriodMarkKernel r src β q H hq hH ?_ kill
  intro y hy
  obtain ⟨e,he⟩ := good
  obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
  exact ⟨x.val,x.property,(he x).symm.trans (congrArg Subtype.val hx)⟩

#print axioms firstPeriodMarkKernelNative
end Q484.Crystal.NeroFirstCopy
