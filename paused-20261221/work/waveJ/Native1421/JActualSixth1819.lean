import JActualFifth1819
namespace Q484.Native1421

theorem sixth18SeparateOrbit {R V I G : Type*} [Field R] [AddCommGroup V] [Module R V]
    [LE I] [Group G] (B : V →ₗ[R] V →ₗ[R] R) (ε : R) (n : ℤ) (x S : R)
    (hn : (n : R) ≠ 0) (hx : x ≠ 0) (v w : I → V) (Z W : Upper18 I → R)
    (action : G → State18 R V I → State18 R V I) (fixed : G → Prop)
    (fm : ∀ g h, fixed g → fixed h → fixed (g*h))
    (am : ∀ g h z, action (g*h) z = action g (action h z))
    (lift : ∀ u, ∃ d h, fixed h ∧ ∀ z, action h z = act18 B ε n u d z)
    (center : ∀ d, ∃ k, fixed k ∧ ∀ z, action k z = act18 B ε n 0 d z) :
    ∃ g : G, fixed g ∧ action g (x,v,Z,S) = (x,w,W,S) := by
  apply fifth18RealizedOrbit B ε n x S hn hx v w Z W action fixed
  intro u c
  obtain ⟨d,h,hh,ha⟩ := lift u
  obtain ⟨k,hk,ka⟩ := center (c-d)
  refine ⟨k*h,fm k h hk hh,?_⟩
  intro z
  rw [am,ha,ka]
  exact congrFun (fourth18Correct B ε n u d c) z

end Q484.Native1421
