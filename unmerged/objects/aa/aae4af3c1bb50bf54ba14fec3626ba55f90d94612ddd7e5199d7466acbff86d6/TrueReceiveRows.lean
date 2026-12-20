import Q484.Local.ReceivingAcceptance
import Q484.Local.ReceivingLabels
import Q484.Main.SelectedRows
import Q484.Main.ReceivingKeep

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical NumberField Fin.CommRing
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main Q484.Projection.ProjectiveChart
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem trueReceiveRows {K I L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ c : ℕ, ∀ {n N : ℕ} [NeZero N] (_ : n = 2*g)
      {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (_ : ¬ p ∣ N)
      {F : Type} [Field F] [NumberField F] [Algebra K F]
      (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
      (C : RegularChart E.total base ρ) (Q : E.ambientPoints F)
      (label : (Fin n → ZMod N) →+ E.ambientPoints F) (_ : Function.Injective label)
      (R : E.points) (_ : N • Q = restrictPoints E.total (fieldPointArrow K F) R)
      (z : E.ambientPoints L) (_ : N • z = restrictPoints E.total (fieldPointArrow K L) R)
      (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (B : ℝ),
      (∀ j : ℕ, j • z = ep (((j : L) / (N : L)) • v)) →
      (∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))) →
      let places := receivingPlaces F place
      let Kv := fun w : ↥places => receiveField F p place ((receivingIndex F place).symm w)
      let embed := fun w : ↥places => algebraMap F (Kv w)
      ∀ (φ : ∀ w, Kv w →+* L), (∀ w x, ‖φ w x‖ = ‖x‖) →
      (∀ w a, φ w (embed w (algebraMap K F a)) = algebraMap K L a) →
      ∃ accept : Bool → ↥places → FullGrid (Fin n) N → Prop,
        (∀ q : ℕ, (n+1)*(2*c)*q ≤ N^2 → ∀ s w x,
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ accept s w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
              Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ s w y, accept s w y → chartKeep C (if s then 0 else Q) label y) ∧
        ∀ w s y, accept s w y → ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          ‖embed w (sectionValue C.U (C.coord t)
            (gridBlock (if s then 0 else Q) label y j).toMul.left (keep j))‖ ≤ B := by
  obtain ⟨c,card⟩ := receivingLabels fw A f i hn g hg hdim
  refine ⟨c,?_⟩
  intro n N inst hd p prime normL hp F _ _ _ place _ _ ρ _ base C Q label hi R hQ z hz
  intro ep v B hpow bound places Kv embed φ isom hbase
  let σ : ↥places → F →ₐ[K] L := fun w =>
    { (φ w).comp (embed w) with commutes' := hbase w }
  let tors := fun (w : ↥places) (j : ℕ) => j • (receivingPoints E (σ w) Q - z)
  have ht (w : ↥places) (j : ℕ) : N • tors w j = 0 := by
    unfold tors
    rw [smul_comm,smul_sub,← map_nsmul,hQ,hz]
    change j • (restrictPoints E.total (receivingArrow (σ w))
      (restrictPoints E.total (fieldPointArrow K F) R) - _) = 0
    rw [restrict_base,sub_self,smul_zero]
  let fail := fun (w : ↥places) (j : ℕ) => univ.filter fun a =>
    ¬ inChart ((receivingTranslate E label (σ w) (tors w j) a).toMul.left ≫ f) i
  have hfail (w : ↥places) (j : ℕ) : (fail w j).card ≤ c*N^(2*(g-1)) :=
    by
    refine le_trans ?_ (card N E label (σ w) (tors w j) hi (by rw [← map_nsmul,ht,map_zero]))
    apply card_le_card
    intro x hx
    simp only [fail,Finset.mem_filter,Finset.mem_univ] at hx ⊢
    exact hx
  let bad := fun w (j : Fin N) => fail w 0 ∪ fail w j.val
  have hbad (w : ↥places) (j : Fin N) :
      (bad w j).card * N^2 ≤ 2*c * Nat.card (Fin n → ZMod N) := by
    apply discarded_fraction hg hd
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hfail w 0) (hfail w j.val))
  let ok := fun (w : ↥places) (x : FullGrid (Fin n) N) =>
    ∀ j, gridLabel x j ∉ bad w x.1
  have row (w : ↥places) (j : ℕ) (a : Fin n → ZMod N) (ha : a ∉ fail w j) :
      rowBound E C.U C.coord B (receivingPoints E (σ w) (j • Q + label a)) := by
    have hc : inChart ((receivingTranslate E label (σ w) (tors w j) a).toMul.left ≫ f) i := by
      by_contra h
      exact ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hn : ‖(N : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)
    have hu : ‖(j : L) / (N : L)‖ ≤ 1 := by
      rw [norm_div,hn,div_one]
      exact (local_norm p L).2.2.2 j
    have hy := bound (tors w j + receivingPoints E (σ w) (label a))
      (by rw [smul_add,ht,← map_nsmul,kummer_label_torsion,map_zero,add_zero]) hc _ hu
    rw [← hpow] at hy
    have he : tors w j + receivingPoints E (σ w) (label a) + j • z =
        receivingPoints E (σ w) (j • Q + label a) := by
      unfold tors
      rw [map_add,map_nsmul,smul_sub]
      abel
    rwa [he] at hy
  have grid (w : ↥places) (s : Bool) (x : FullGrid (Fin n) N) (hx : ok w x) :
      ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock (if s then 0 else Q) label x j)) := by
    rintro (_ | j)
    · have h := hx none
      cases s
      · exact row w x.1.val x.2.1 (fun h' => h (mem_union_right _ h'))
      · simpa [gridBlock] using row w 0 x.2.1 (fun h' => h (mem_union_left _ h'))
    · simpa [gridBlock] using row w 0 (x.2.2 j) (fun h' => hx (some j) (mem_union_left _ h'))
  refine ⟨fun _ => ok,?_,?_,?_⟩
  · intro q hq s w x
    refine le_trans ?_ (translationFiber (bad w) (2*c) q (hbad w) hq x)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro a ha
    simp only [Finset.mem_filter,Finset.mem_univ] at ha ⊢
    exact ha
  · intro s w y hy
    exact (grid_sections C (σ w) _ label y (grid w s y hy)).choose
  · intro w s y hy keep j t
    obtain ⟨_,h⟩ := grid_sections C (σ w) _ label y (grid w s y hy)
    rw [← isom]
    exact h j t

#print axioms trueReceiveRows
end Q484.Mixed
