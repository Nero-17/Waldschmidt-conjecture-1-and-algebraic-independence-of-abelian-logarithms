import Q484.CrystalFull.Deuring72Effective
import Q484.CrystalFull.Deuring72FamilyCharts
import Q484.CrystalFull.Deuring72SpecialCharts
open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal
open IsLocalRing
universe u
open scoped TensorProduct
set_option maxHeartbeats 4500000

theorem deuring72_flat_charts (B : Type u) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    {R : Type u} [CommRing R] [Algebra B R] [Module.Finite B R] [Module.Free B R]
    (ε : R →ₐ[B] B) (S : R →ₐ[B] R) (Δ : R →ₐ[B] R ⊗[B] R)
    {k : Type u} [Field k] {D H : Type u} [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] [Module.Finite k D]
    (η : D →ₐ[k] k) {X : Scheme.{u}} (b : X ⟶ Spec (.of k)) (O : Spec (.of k) ⟶ X)
    (ι : Spec (.of D) ⟶ X) [Mono ι]
    (hι : ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k D)))
    (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι = O)
    (β δ n : X ⟶ X) (comp : β ≫ δ = n)
    (ker : IsPullback ι (Spec.map (CommRingCat.ofHom (algebraMap k D))) δ O)
    (tors : Spec (.of H) ⟶ X)
    [Mono tors] (zero : O ≫ δ = O)
    (kt : IsPullback tors (Spec.map (CommRingCat.ofHom (algebraMap k H))) n O)
    {A : Type u} [CommRing A] [Algebra k A] (ιβ : Spec (.of A) ⟶ X) [Mono ιβ]
    (kerβ : IsPullback ιβ (Spec.map (CommRingCat.ofHom (algebraMap k A))) β O)
    (tangent : ∀ P : Spec (.of (DualNumber k)) ⟶ X,
      P ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) →
      Spec.map (CommRingCat.ofHom (traceDualBase k)) ≫ P = O →
      P ≫ δ = P ≫ b ≫ O → P = P ≫ b ≫ O)
    (o : H →ₐ[k] k) (i : D →ₐ[k] D) (j : H →ₐ[k] H)
    (d : D →ₐ[k] D ⊗[k] D) (m : H →ₐ[k] H ⊗[k] H)
    (N : X ⟶ X)
    (ho : Spec.map (CommRingCat.ofHom o.toRingHom) ≫ tors = O)
    (hi : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ ι = ι ≫ N)
    (hj : Spec.map (CommRingCat.ofHom j.toRingHom) ≫ tors = tors ≫ N)
    (hO : O ≫ β = O) (hN : N ≫ β = β ≫ N)
    (hON : O ≫ N = O) (hNN : N ≫ N = 𝟙 X)
    (add : ∀ (T : Type u) [CommRing T] [Algebra k T],
      (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X))
    (hm : ∀ (T : Type u) [CommRing T] [Algebra k T] (x y : H →ₐ[k] T),
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)).comp m).toRingHom) ≫ tors =
        add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
          (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors))
    (hd : ∀ (T : Type u) [CommRing T] [Algebra k T] (a b : D →ₐ[k] T),
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.lift a b (fun _ _ => mul_comm _ _)).comp d).toRingHom) ≫ ι =
        add T (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ι)
          (Spec.map (CommRingCat.ofHom b.toRingHom) ≫ ι))
    (hβ : ∀ (T : Type u) [CommRing T] [Algebra k T] (x y : H →ₐ[k] T),
      add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors) ≫ β =
      add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors ≫ β)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors ≫ β))
    (hOO : add k O O = O)
    (c : k →+* B ⧸ (maximalIdeal B).map (algebraMap B B))
    (q : H ≃+* R ⧸ (maximalIdeal B).map (algebraMap B R))
    (sc : ∀ a : k, ∃ b : B, q (algebraMap k H a) = traceClosedMap B R (algebraMap B R b))
    (unitRed : ∀ y, traceClosedInduced B ε (q y) = c (o y))
    (invRed : ∀ y, traceClosedInduced B S (q y) = q (j y))
    (mulRed : ∀ y, traceClosedInduced B Δ (q y) = traceClosedTensor B q sc (m y))
    {Y : Scheme.{u}} (π : X ⟶ Y) [Mono π] [Flat β] [Surjective β] [IsFinite β] (βb : β ≫ b = b) (ob : O ≫ b = 𝟙 _) (t : Spec (.of R) ⟶ Y)
    (ht : tors ≫ π = Spec.map (CommRingCat.ofHom
      (q.symm.toRingHom.comp (traceClosedMap B R))) ≫ t) :
    ∃ a : R, IsIdempotentElem a ∧
      let Q := R ⧸ Ideal.span ({1-a} : Set R)
      let h := Ideal.Quotient.mkₐ B (Ideal.span ({1-a} : Set R))
      Module.Finite B Q ∧ Module.Free B Q ∧ IsClosedImmersion (traceBranchSpec a) ∧
      (∃ (ε' : Q →ₐ[B] B) (S' : Q →ₐ[B] Q) (Δ' : Q →ₐ[B] Q ⊗[B] Q),
        ε'.comp h = ε ∧ S'.comp h = h.comp S ∧
        Δ'.comp h = (Algebra.TensorProduct.map h h).comp Δ) ∧
      ∀ {Z V : Scheme.{u}} (base : Z ⟶ Spec (.of k)) (O' : Spec (.of k) ⟶ Z)
        (π' : Z ⟶ V) (F : Y ⟶ V) (f : X ⟶ Z) [Flat f] [Surjective f] [IsFinite f],
        π ≫ F = f ≫ π' → f ≫ base = b → O ≫ f = O' →
        ∀ i' : Spec (.of (Q ⧸ (maximalIdeal B).map (algebraMap B Q))) ⟶ X,
        i' ≫ π = Spec.map (CommRingCat.ofHom (traceClosedMap B Q)) ≫ traceBranchSpec a ≫ t →
        IsPullback i' (i' ≫ b) f O' →
        ∀ sub : ∀ {T : Scheme.{u}} (x y : T ⟶ X), x ≫ b = y ≫ b → (T ⟶ X),
        (∀ {T : Scheme.{u}} (x y : T ⟶ X) (h : x ≫ b = y ≫ b),
          x ≫ f = y ≫ f ↔ sub x y h ≫ f = (sub x y h ≫ b) ≫ O') →
        (∀ {T : Scheme.{u}} (x y : T ⟶ X) (h : x ≫ b = y ≫ b),
          x ≫ β = y ≫ β ↔ sub x y h ≫ β = (sub x y h ≫ b) ≫ O) →
        ∀ {P : Type u} (act : P → P) (pt : P → (Spec (.of k) ⟶ X)),
        (∀ x, pt x ≫ β = pt (act x)) →
        ∃ e : Z ≅ X, f ≫ e.hom = β ∧ e.hom ≫ b = base ∧ O' ≫ e.hom = O ∧
          ∀ x, (pt x ≫ π) ≫ F = pt (act x) ≫ e.inv ≫ π' := by
  obtain ⟨a,ha,finite,free,closed,ops,charts⟩ :=
    deuring72_family_charts B ε S Δ η b O ι hι unit β δ n comp ker tors zero kt ιβ kerβ
      tangent o i j d m N ho hi hj hO hN hON hNN add hm hd hβ hOO c q sc unitRed invRed
      mulRed π βb ob t ht
  refine ⟨a,ha,finite,free,closed,ops,?_⟩
  intro Z V base O' π' F f ff fs fi square fb fo i' hi' k₁ sub sf sb P act pt hpt
  have hb : ιβ ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    simpa only [Category.assoc, βb, ob, Category.comp_id] using
      congrArg (fun r => r ≫ b) kerβ.w
  have k₂ : IsPullback ιβ (ιβ ≫ b) β O := by rw [hb]; exact kerβ
  have uf := deuring72_effective b base f β O' O fb i' k₁ sub
    (fun x y h => (sf x y h).mp) (fun x y h => (sb x y h).mpr)
  have ug := deuring72_effective b b β f O O' βb ιβ k₂ sub
    (fun x y h => (sb x y h).mp) (fun x y h => (sf x y h).mpr)
  exact charts base O' π' F f square fb fo i' hi' k₁ uf ug act pt hpt

#print axioms deuring72_flat_charts
end Q484.CrystalFull
