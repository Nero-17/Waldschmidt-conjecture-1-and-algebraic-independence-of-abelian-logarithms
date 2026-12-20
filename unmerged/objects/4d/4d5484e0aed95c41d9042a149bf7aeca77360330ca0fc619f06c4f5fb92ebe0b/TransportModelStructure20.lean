import Q484.CrystalFull.TransportModelTerm20
import Q484.CrystalFull.TransportModelPD20
namespace Q484.CrystalFull
universe u
set_option maxHeartbeats 1500000
theorem pdModelStructure20 {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] {I : Ideal R} (g : DividedPowers I)
    (j : A →ₐ[R] PDProduct20 g B) (hj : Function.Injective j)
    (range : ∀ z, (∃ a, j a = z) ↔ ∃ t, PDTerm20.value g B t = z) :
    ∃ (J : Ideal A) (d : DividedPowers J),
      (∀ x, x ∈ J ↔ ∀ m : PDTest20 g B, j x m ∈ m.M) ∧
      (∀ m : PDTest20 g B, d.IsDPMorphism m.d ((pdModelEval20 g B m).comp j).toRingHom) ∧
      g.IsDPMorphism d (algebraMap R A) := by
  classical
  let f (m : PDTest20 g B) := ((pdModelEval20 g B m).comp j).toRingHom
  let J := ⨅ m : PDTest20 g B, m.M.comap (f m)
  have mem (x : A) : x ∈ J ↔ ∀ m : PDTest20 g B, j x m ∈ m.M := by
    unfold J
    rw [Submodule.mem_iInf]
    rfl
  have sep (x y : A) (h : ∀ m, f m x = f m y) : x = y := hj (funext h)
  have dp (n : ℕ) (x : A) (hx : x ∈ J) :
      ∃ y, ∀ m : PDTest20 g B, f m y = m.d.dpow n (f m x) := by
    obtain ⟨t,ht⟩ := (range (j x)).mp ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := (range (PDTerm20.value g B (.gamma n t))).mpr ⟨_,rfl⟩
    refine ⟨y,fun m => ?_⟩
    change j y m = m.d.dpow n (j x m)
    rw [hy,PDTerm20.value,ht,if_pos ((mem x).mp hx)]
  obtain ⟨d,ev⟩ := modelPD20 (S := fun m : PDTest20 g B => m.S) f sep
    (fun m => m.M) (fun m => m.d) J mem dp
  have alg (m : PDTest20 g B) (r : R) : f m (algebraMap R A r) = algebraMap R m.S r :=
    ((pdModelEval20 g B m).comp j).commutes r
  have base (r : R) (hr : r ∈ I) : algebraMap R A r ∈ J := by
    apply (mem _).mpr
    intro m
    change f m (algebraMap R A r) ∈ m.M
    rw [alg]
    exact m.base.ideal_comp (Ideal.mem_map_of_mem _ hr)
  refine ⟨J,d,mem,ev,Ideal.map_le_iff_le_comap.mpr (fun r hr => base r hr),?_⟩
  intro n r hr
  apply sep
  intro m
  rw [(ev m).map_dpow (base r hr),alg,alg,m.base.dpow_comp r hr]
#print axioms pdModelStructure20
end Q484.CrystalFull

