import Mathlib
namespace Q484.Native1421
theorem uniqueTranscendentalPencil {F K T : Type*}
    [Field F] [Field K] [Field T] [Algebra F T] [Algebra K T]
    (r : Bool → K) (degenerate : K → Prop)
    (ht : Transcendental F (algebraMap K T (r false / r true)))
    (hd : ∀ c, degenerate c ↔ c = r false / r true) :
    (∃! c, degenerate c) ∧
    (∀ c, degenerate c → Transcendental F (algebraMap K T c)) := by
  refine ⟨⟨r false / r true, (hd _).mpr rfl, fun c hc => (hd c).mp hc⟩, ?_⟩
  intro c hc
  rw [(hd c).mp hc]
  exact ht
end Q484.Native1421
