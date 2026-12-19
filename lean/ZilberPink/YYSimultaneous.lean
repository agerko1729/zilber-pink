import ZilberPink.YYReplica
import Mathlib.Data.Nat.Find

/-!
# One choice of samples for unboundedly many successful replicas

Countably many probability-one template requirements may be imposed
at the same time. The sample at a cloud index is independent of the
replica number being tested.
-/

namespace ZilberPink.Transport.Replica
open Filter MeasureTheory Topology
noncomputable section

variable {B : Type*} {Ω : B → Type*} [∀ b, MeasurableSpace (Ω b)]
  {μ : ∀ b, Measure (Ω b)} [∀ b, IsProbabilityMeasure (μ b)]
  {l : Ultrafilter B} {A : ℕ → Event Ω}

/-- A finite prefix of the selected events still has positive limiting mass. -/
theorem Recurrent.prefixes (h : Recurrent μ l A) (hm : ∀ n b, MeasurableSet (A n b)) :
    ∃ q : ℕ → ℕ, (∀ k, k ≤ q k) ∧ ∀ k, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ b in (l : Filter B), δ ≤ (μ b).real {x | ∀ j < k, x ∈ A (q j) b} := by
  classical
  let State := {C : Event Ω // (∀ b, MeasurableSet (C b)) ∧
    Recurrent μ l (fun j b => C b ∩ A j b)}
  let init : State := ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, by simpa using h⟩
  have hnext (k : ℕ) (C : State) :
      ∃ (n : ℕ) (D : State), k ≤ n ∧ ∀ b, D.val b = C.val b ∩ A n b := by
    obtain ⟨n,hn,he⟩ := C.property.2.overlap (fun j b => (C.property.1 b).inter (hm j b)) k
    have hh : Recurrent μ l (fun j b => (C.val b ∩ A n b) ∩ A j b) := by
      convert he using 1
      ext j b x
      simp only [Set.mem_inter_iff]
      tauto
    exact ⟨n,⟨fun b => C.val b ∩ A n b, fun b => (C.property.1 b).inter (hm n b),hh⟩,
      hn,fun _ => rfl⟩
  choose n D hn he using hnext
  let S : ℕ → State := Nat.rec init D
  let q := fun k => n k (S k)
  refine ⟨q,fun k => hn k (S k), ?_⟩
  have hs (k : ℕ) (b : B) : (S k).val b ⊆ {x | ∀ j < k, x ∈ A (q j) b} := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx j hj
      rw [show S (k+1) = D k (S k) from rfl, he] at hx
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
      · exact ih hx.1 j hj
      · exact hx.2
  intro k
  obtain ⟨δ,hδ,hfreq⟩ := (S k).property.2
  obtain ⟨j,hj⟩ := hfreq.exists
  refine ⟨δ,hδ,hj.mono fun b hb => ?_⟩
  exact hb.trans (measureReal_mono (Set.inter_subset_left.trans (hs k b)) (measure_ne_top _ _))

private theorem positive_with_templates {C : Event Ω} {T : ℕ → Event Ω} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ᶠ b in (l : Filter B), δ ≤ (μ b).real (C b))
    (hm : ∀ n b, MeasurableSet (T n b))
    (ht : ∀ n, Tendsto (fun b => (μ b).real (T n b)) (l : Filter B) (𝓝 1)) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b in (l : Filter B),
      ε ≤ (μ b).real {x ∈ C b | ∀ j < k, x ∈ T j b} := by
  induction k with
  | zero => exact ⟨δ,hδ,by simpa using h⟩
  | succ k ih =>
    obtain ⟨ε,he,he'⟩ := ih
    refine ⟨ε/2, by positivity, ?_⟩
    filter_upwards [he',(ht k).eventually (lt_mem_nhds (show 1 - ε/2 < 1 by linarith))] with b hb hb'
    let U := {x ∈ C b | ∀ j < k, x ∈ T j b}
    have eq : {x ∈ C b | ∀ j < k+1, x ∈ T j b} = U ∩ T k b := by
      ext x
      simp only [U, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · exact fun hx => ⟨⟨hx.1, fun j hj => hx.2 j (by omega)⟩,hx.2 k (by omega)⟩
      · rintro ⟨⟨hx,hu⟩,hv⟩
        refine ⟨hx,fun j hj => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
        · exact hu j hj
        · exact hv
    rw [eq]
    change ε ≤ (μ b).real U at hb
    have hadd := measureReal_union_add_inter (μ := μ b) (s := U) (hm k b)
      (measure_ne_top _ _) (measure_ne_top _ _)
    have hu : (μ b).real (U ∪ T k b) ≤ 1 := measureReal_le_one
    linarith only [hb,hb',hadd,hu]

/-- At fixed scale choose one sample per cloud index. It stabilizes the
finite place data, satisfies every fixed template eventually, and works
eventually at each index of an unbounded sequence of replicas. -/
theorem Recurrent.select {T : ℕ → Event Ω} (h : Recurrent μ l A)
    (hm : ∀ n b, MeasurableSet (A n b)) (htm : ∀ n b, MeasurableSet (T n b))
    (ht : ∀ n, Tendsto (fun b => (μ b).real (T n b)) (l : Filter B) (𝓝 1))
    (size : B → ℕ) (hinf : Tendsto size (l : Filter B) atTop)
    {E : Type*} [Finite E] (place : ∀ b, Ω b → E) :
    ∃ (x : ∀ b, Ω b) (e : E) (q : ℕ → ℕ), (∀ k, k ≤ q k) ∧
      (∀ᶠ b in (l : Filter B), place b (x b) = e) ∧
      ∀ k, ∀ᶠ b in (l : Filter B), x b ∈ T k b ∧ x b ∈ A (q k) b := by
  classical
  obtain ⟨q,hq,hprefix⟩ := h.prefixes hm
  let Ok (b : B) (k : ℕ) := ∃ x : Ω b, ∀ j < k, x ∈ T j b ∧ x ∈ A (q j) b
  have hz (b : B) : Ok b 0 := by
    exact ⟨(nonempty_of_isProbabilityMeasure (μ b)).some,by simp⟩
  have heach (k : ℕ) : ∀ᶠ b in (l : Filter B), Ok b k := by
    obtain ⟨δ,hδ,hb⟩ := hprefix k
    obtain ⟨ε,hε,he⟩ := positive_with_templates hδ hb htm ht k
    filter_upwards [he] with b hb'
    have hne : {x | (∀ j < k, x ∈ A (q j) b) ∧ ∀ j < k, x ∈ T j b}.Nonempty := by
      by_contra hh
      rw [Set.not_nonempty_iff_eq_empty.mp hh, measureReal_empty] at hb'
      exact (not_le_of_gt hε) hb'
    obtain ⟨x,hx,hx'⟩ := hne
    exact ⟨x, fun j hj => ⟨hx' j hj,hx j hj⟩⟩
  let m := fun b => Nat.findGreatest (Ok b) (size b)
  have hok (b : B) : Ok b (m b) := Nat.findGreatest_spec (Nat.zero_le _) (hz b)
  choose x hx using hok
  have he : ∃ e, ∀ᶠ b in (l : Filter B), place b (x b) = e :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨e,he⟩ := he
  refine ⟨x,e,q,hq,he,fun k => ?_⟩
  filter_upwards [heach (k+1),hinf.eventually (eventually_ge_atTop (k+1))] with b hb hb'
  exact hx b k (Nat.le_findGreatest hb' hb)

end
end ZilberPink.Transport.Replica
