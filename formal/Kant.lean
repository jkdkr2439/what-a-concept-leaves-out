import Std

/- What a Concept Leaves Out
   Standalone Lean 4.27.0 proof file. The symbols below model stipulated
   histories and tasks. No psychological or historical premise is an axiom. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Perspective
section Identification
variable {W E T J Z : Type}

/-- The record fibre and the possible answers on it, equation (1). -/
def fibre (r : W → E) (e : E) (w : W) : Prop := r w = e
def possible (r : W → E) (t : W → T) (e : E) (y : T) : Prop :=
  ∃ w, fibre r e w ∧ t w = y

theorem unique_at (r : W → E) (t : W → T) (e : E) (w : W) (hw : r w = e) :
    (∀ y, possible r t e y ↔ y = t w) ↔ (∀ v, r v = e → t v = t w) := by
  constructor
  · intro h v hv
    exact (h (t v)).mp ⟨v,hv,rfl⟩
  · intro h y
    constructor
    · rintro ⟨v,hv,hvy⟩
      exact hvy.symm.trans (h v hv)
    · intro hy
      exact ⟨w,hw,hy.symm⟩

/-- Proposition 1. The decision rule is defined only on attained records. -/
def ImageOf (r : W → E) := { e : E // ∃ w, r w = e }
def observed (r : W → E) (w : W) : ImageOf r := ⟨r w,w,rfl⟩

theorem factorization (r : W → E) (t : W → T) :
    (∃ f : ImageOf r → T, ∀ w, t w = f (observed r w)) ↔
    (∀ u v, r u = r v → t u = t v) := by
  constructor
  · rintro ⟨f,h⟩ u v he
    have k : observed r u = observed r v := Subtype.ext he
    rw [h u,h v,k]
  · intro h
    refine ⟨fun e => t (Classical.choose e.property), ?_⟩
    intro w
    apply h
    exact (Classical.choose_spec (observed r w).property).symm

/-- Equations (8)-(9). Pairs are quantified in either order, not counted here. -/
def resolves (r : W → E) (t : W → T) (e : E) (z : J → W → Z) (H : J → Prop) :=
  ∀ u v, r u = e → r v = e → (∀ j, H j → z j u = z j v) → t u = t v

def covers (r : W → E) (t : W → T) (e : E) (z : J → W → Z) (H : J → Prop) :=
  ∀ u v, r u = e → r v = e → t u ≠ t v → ∃ j, H j ∧ z j u ≠ z j v

theorem separation (r : W → E) (t : W → T) (e : E) (z : J → W → Z) (H : J → Prop) :
    resolves r t e z H ↔ covers r t e z H := by
  constructor
  · intro h u v hu hv hn
    apply Classical.byContradiction
    intro no
    apply hn
    apply h u v hu hv
    intro j hj
    exact Classical.byContradiction fun ne => no ⟨j,hj,ne⟩
  · intro h u v hu hv same
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,hj,neq⟩ := h u v hu hv ne
    exact neq (same j hj)

theorem sufficient_superset (r : W → E) (t : W → T) (e : E) (z : J → W → Z)
    (H G : J → Prop) (h : resolves r t e z H) (sub : ∀ j, H j → G j) :
    resolves r t e z G := by
  intro u v a b same
  exact h u v a b (fun j hj => same j (sub j hj))

/-- Safe simultaneous deletion needs a surviving separator for each conflict. -/
theorem delete_criterion (r : W → E) (t : W → T) (e : E) (z : J → W → Z)
    (H drop : J → Prop) :
    resolves r t e z (fun j => H j ∧ ¬drop j) ↔
    ∀ u v, r u = e → r v = e → t u ≠ t v →
       ∃ j, (H j ∧ ¬drop j) ∧ z j u ≠ z j v :=
  separation r t e z _

/-- Repeating or recoding the same data cannot repair an unresolved pair. -/
theorem deterministic_reuse (r : W → E) (t : W → T) (f : E → Z) (u v : W)
    (he : r u = r v) (ht : t u ≠ t v) :
    ¬ ∃ g : Z → T, ∀ w, t w = g (f (r w)) := by
  rintro ⟨g,h⟩
  apply ht
  rw [h u,h v,he]
end Identification

namespace Trace
/- Equation (15). A record at one stage may have a different type from the next.
   The hypothesis concerns only the chosen pair and only the inspected prefix. -/
variable {W : Type} {Z : Nat → Type} (r : (i : Nat) → W → Z i) (u v : W)

def persists (n : Nat) : Prop :=
  ∀ i, i < n → r i u = r i v → r (i+1) u = r (i+1) v

def onset (n j : Nat) : Prop :=
  j ≤ n ∧ ∀ i, i ≤ n → (r i u = r i v ↔ j ≤ i)

theorem recoding (n : Nat) (f : (i : Nat) → Z i → Z (i+1))
    (h : ∀ i, i < n → ∀ w, r (i+1) w = f i (r i w)) :
    persists r u v n := by
  intro i hi eq
  rw [h i hi u, h i hi v, eq]

theorem merge_onset (n : Nat) (h : persists r u v n) (last : r n u = r n v) :
    ∃ j, onset r u v n j := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact iff_of_true last (Nat.le_refl _)
  | succ n ih =>
    by_cases prev : r n u = r n v
    · obtain ⟨j,hj,cut⟩ := ih (fun i hi => h i (by omega)) prev
      refine ⟨j, by omega, ?_⟩
      intro i hi
      by_cases older : i ≤ n
      · exact cut i older
      · have : i = n+1 := by omega
        subst i
        exact iff_of_true last (by omega)
    · have earlier : ∀ i, i ≤ n → r i u ≠ r i v := by
        intro i hi eq
        apply prev
        have up : ∀ k, i ≤ k → k ≤ n → r k u = r k v := by
          intro k
          induction k with
          | zero =>
            intro hk _
            have : i = 0 := by omega
            subst i
            exact eq
          | succ k step =>
            intro hk hn
            by_cases isStart : i = k+1
            · subst i
              exact eq
            · exact h k (by omega) (step (by omega) (by omega))
        exact up n hi (Nat.le_refl _)
      refine ⟨n+1, Nat.le_refl _, ?_⟩
      intro i hi
      by_cases older : i ≤ n
      · exact iff_of_false (earlier i older) (by omega)
      · have : i = n+1 := by omega
        subst i
        exact iff_of_true last (Nat.le_refl _)

theorem unique_onset (n : Nat) (h : persists r u v n) (last : r n u = r n v) :
    ∃ j, onset r u v n j ∧ ∀ k, onset r u v n k → k = j := by
  obtain ⟨j,hj,cut⟩ := merge_onset r u v n h last
  refine ⟨j, ⟨hj,cut⟩, ?_⟩
  rintro k ⟨hk,other⟩
  exact Nat.le_antisymm
    ((other j hj).mp ((cut j hj).mpr (Nat.le_refl _)))
    ((cut k hk).mp ((other k hk).mpr (Nat.le_refl _)))

end Trace

section Decision
variable {A B W : Type}

/-- Nonempty list of actions, given as a head and a tail. -/
def best (a : A) (f : A → Rat) : List A → Rat
  | [] => f a
  | b::as => min (f b) (best a f as)

theorem best_attained (a : A) (f : A → Rat) (as : List A) :
    ∃ b ∈ (a::as), f b = best a f as := by
  induction as with
  | nil => exact ⟨a,by simp,rfl⟩
  | cons c cs ih =>
    obtain ⟨b,hb,he⟩ := ih
    rw [best,Rat.min_def]
    split
    · exact ⟨c,by simp,rfl⟩
    · exact ⟨b,by simp only [List.mem_cons] at *; grind,he⟩

theorem best_le (a : A) (f : A → Rat) (as : List A) (b : A) (hb : b ∈ a::as) :
    best a f as ≤ f b := by
  induction as with
  | nil =>
    have h : b = a := by simpa using hb
    rw [h,best]
    exact Rat.le_refl
  | cons c cs ih =>
    rw [best,Rat.min_def]
    have h : b = c ∨ b ∈ a::cs := by simp only [List.mem_cons] at *; grind
    rcases h with he | he
    · subst b; split <;> grind
    · have hi := ih he
      split <;> grind

def total (l : List B) (f : B → Rat) : Rat := (l.map f).sum

theorem total_le (l : List B) (f g : B → Rat) (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    have head := h b (by simp)
    have tail := ih (fun i hi => h i (by simp [hi]))
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

theorem total_eq_iff (l : List B) (f g : B → Rat) (h : ∀ i ∈ l, f i ≤ g i) :
    total l f = total l g ↔ ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp [total]
  | cons b bs ih =>
    have head := h b (by simp)
    have rest : ∀ i ∈ bs, f i ≤ g i := fun i hi => h i (by simp [hi])
    have tail := total_le bs f g rest
    have eq := ih rest
    simp only [total,List.map_cons,List.sum_cons] at *
    constructor
    · intro he
      have k : f b = g b ∧ (bs.map f).sum = (bs.map g).sum := by grind
      intro i hi
      rcases List.mem_cons.mp hi with rfl | ht
      · exact k.1
      · exact eq.mp k.2 i ht
    · intro hall
      rw [hall b (by simp), eq.mpr (fun i hi => hall i (by simp [hi]))]

/-- Each row is a signal cell. L b a is the unnormalised weighted loss in that cell. -/
def informed (a : A) (as : List A) (cells : List B) (L : B → A → Rat) : Rat :=
  total cells (fun b => best a (L b) as)
def blind (a : A) (as : List A) (cells : List B) (L : B → A → Rat) : Rat :=
  best a (fun i => total cells (fun b => L b i)) as
def value (a : A) (as : List A) (cells : List B) (L : B → A → Rat) : Rat :=
  blind a as cells L - informed a as cells L

theorem informed_le_action (a : A) (as : List A) (cells : List B) (L : B → A → Rat)
    (i : A) (hi : i ∈ a::as) :
    informed a as cells L ≤ total cells (fun b => L b i) :=
  total_le _ _ _ (fun b _ => best_le a (L b) as i hi)

theorem value_nonnegative (a : A) (as : List A) (cells : List B) (L : B → A → Rat) :
    0 ≤ value a as cells L := by
  obtain ⟨i,hi,he⟩ := best_attained a (fun i => total cells (fun b => L b i)) as
  have h := informed_le_action a as cells L i hi
  change total cells (fun b => L b i) = blind a as cells L at he
  unfold value
  grind

/-- The zero-value criterion includes ties, constant signals and zero-mass rows. -/
theorem value_zero_iff (a : A) (as : List A) (cells : List B) (L : B → A → Rat) :
    value a as cells L = 0 ↔
    ∃ i ∈ a::as, ∀ b ∈ cells, L b i = best a (L b) as := by
  constructor
  · intro hz
    obtain ⟨i,hi,he⟩ := best_attained a (fun i => total cells (fun b => L b i)) as
    refine ⟨i,hi,?_⟩
    have h : informed a as cells L = total cells (fun b => L b i) := by
      change total cells (fun b => L b i) = blind a as cells L at he
      unfold value at hz
      grind
    have eq := (total_eq_iff cells (fun b => best a (L b) as) (fun b => L b i)
      (fun b _ => best_le a (L b) as i hi)).mp h
    exact fun b hb => (eq b hb).symm
  · rintro ⟨i,hi,he⟩
    have h : informed a as cells L = total cells (fun b => L b i) :=
      (total_eq_iff cells (fun b => best a (L b) as) (fun b => L b i)
        (fun b _ => best_le a (L b) as i hi)).mpr (fun b hb => (he b hb).symm)
    have hb : blind a as cells L ≤ total cells (fun b => L b i) :=
      best_le a _ as i hi
    have hv := value_nonnegative a as cells L
    unfold value at *
    grind
end Decision

section Grouping
variable {A Z W : Type}

theorem total_plus (xs : List W) (f g : W → Rat) :
    total xs (fun w => f w + g w) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total,Rat.zero_add]
  | cons w ws ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind

theorem all_zero (xs : List W) (f : W → Rat) (h : ∀ w ∈ xs, f w = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    have ht := ih (fun u hu => h u (by simp [hu]))
    have hw := h w (by simp)
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [hw,ht,Rat.zero_add]

theorem swap_totals (xs : List Z) (ys : List W) (f : Z → W → Rat) :
    total xs (fun z => total ys (f z)) =
    total ys (fun w => total xs (fun z => f z w)) := by
  induction xs with
  | nil => exact (all_zero _ _ (fun _ _ => rfl)).symm
  | cons z zs ih =>
    change total ys (f z) + total zs (fun a => total ys (f a)) =
      total ys (fun w => f z w + total zs (fun a => f a w))
    rw [total_plus,ih]

theorem single_hit [DecidableEq Z] (zs : List Z) (z : Z) (q : Rat)
    (hn : zs.Nodup) (hz : z ∈ zs) :
    total zs (fun x => if z = x then q else (0:Rat)) = q := by
  induction zs with
  | nil => simp at hz
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    change (if z = x then q else 0) + total xs (fun i => if z = i then q else 0) = q
    by_cases h : z = x
    · subst x
      have ht : total xs (fun i => if z = i then q else (0:Rat)) = 0 := by
        apply all_zero
        intro i hi
        have ne : z ≠ i := fun eq => hh.1 (eq.symm ▸ hi)
        exact if_neg ne
      rw [ht,if_pos rfl,Rat.add_zero]
    · rw [if_neg h,Rat.zero_add]
      exact ih hh.2 ((List.mem_cons.mp hz).resolve_left h)

/-- Equation (3) as a finite list of states, with their masses folded into loss. -/
def cell [DecidableEq Z] (ws : List W) (p : W → Rat) (loss : A → W → Rat)
    (signal : W → Z) (z : Z) (a : A) :=
  total ws (fun w => if signal w = z then p w * loss a w else 0)

theorem aggregate [DecidableEq Z] (ws : List W) (p : W → Rat) (loss : A → W → Rat)
    (signal : W → Z) (zs : List Z) (hn : zs.Nodup)
    (hc : ∀ w ∈ ws, signal w ∈ zs) (a : A) :
    total zs (fun z => cell ws p loss signal z a) = total ws (fun w => p w * loss a w) := by
  unfold cell
  rw [swap_totals zs ws (fun z w => if signal w = z then p w * loss a w else 0)]
  unfold total
  congr 1
  apply List.map_congr_left
  intro w hw
  exact single_hit zs (signal w) _ hn (hc w hw)

theorem finite_risk [DecidableEq Z] (ws : List W) (p : W → Rat) (loss : A → W → Rat)
    (signal : W → Z) (zs : List Z) (hn : zs.Nodup) (hc : ∀ w ∈ ws, signal w ∈ zs)
    (a : A) (as : List A) :
    informed a as zs (cell ws p loss signal) ≤
    best a (fun i => total ws (fun w => p w * loss i w)) as := by
  obtain ⟨i,hi,he⟩ := best_attained a (fun i => total ws (fun w => p w * loss i w)) as
  have h := informed_le_action a as zs (cell ws p loss signal) i hi
  rw [aggregate ws p loss signal zs hn hc i,he] at h
  exact h
end Grouping

namespace Classroom
abbrev World := Bool × Bool
def states : List World := [(false,false),(false,true),(true,false),(true,true)]
def bits := [false,true]
def s (w : World) := w.1
def l (w : World) := w.2
def x (w : World) := xor (s w) (l w)
def uniform (_w : World) : Rat := 1/4
def linked (w : World) : Rat := if s w = l w then 1/2 else 0
def err (t : World → Bool) (fp fn : Rat) (a : Bool) (w : World) : Rat :=
  if a = t w then 0 else if a then fp else fn

def risk {B : Type} [DecidableEq B] (p : World → Rat) (t : World → Bool)
    (fp fn : Rat) (z : World → B) (zs : List B) :=
  informed false [true] zs (cell states p (err t fp fn) z)

def base (p : World → Rat) (t : World → Bool) (fp fn : Rat) :=
  risk p t fp fn (fun _ => ()) [()]
def post (p : World → Rat) (t : World → Bool) (fp fn : Rat) (z : World → Bool) :=
  risk p t fp fn z bits

theorem table_one :
    base uniform s 1 1 = 1/2 ∧ post uniform s 1 1 s = 0 ∧
    base uniform l 1 1 = 1/2 ∧ post uniform l 1 1 s = 1/2 ∧
    base uniform s 1 1 - post uniform s 1 1 s - 1/10 = 2/5 ∧
    base uniform l 1 1 - post uniform l 1 1 s - 1/10 = -1/10 ∧
    base linked l 1 1 = 1/2 ∧ post linked l 1 1 s = 0 := by decide +kernel

theorem joint_value :
    post uniform l 1 1 x = 1/2 ∧ post uniform l 1 1 s = 1/2 ∧
    risk uniform l 1 1 (fun w => (s w,x w)) states = 0 := by decide +kernel

theorem recover (w : World) : xor (s w) (x w) = l w := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> rfl

inductive Test where
  | schedule | line | diff
  deriving DecidableEq
def readout : Test → World → Bool
  | .schedule => s
  | .line => l
  | .diff => x
def enough (H : Test → Prop) := resolves (fun _ => ()) l () readout H

/-- An exhaustive description of every subset, including the empty one. -/
theorem subsets (H : Test → Prop) :
    enough H ↔ H .line ∨ (H .schedule ∧ H .diff) := by
  constructor
  · intro h
    by_cases hl : H .line
    · exact Or.inl hl
    right
    constructor
    · apply Classical.byContradiction
      intro hs
      have bad := h (false,false) (true,true) rfl rfl (by
        intro j hj
        cases j with
        | line => exact (hl hj).elim
        | schedule => exact (hs hj).elim
        | diff => rfl)
      exact Bool.false_ne_true bad
    · apply Classical.byContradiction
      intro hx
      have bad := h (false,false) (false,true) rfl rfl (by
        intro j hj
        cases j with
        | line => exact (hl hj).elim
        | schedule => rfl
        | diff => exact (hx hj).elim)
      exact Bool.false_ne_true bad
  · intro h u v _ _ he
    rcases h with a | ⟨b,c⟩
    · exact he .line a
    · have hs : s u = s v := he .schedule b
      have hx : x u = x v := he .diff c
      have eq : xor (s u) (x u) = xor (s v) (x v) := by rw [hs,hx]
      exact (recover u).symm.trans (eq.trans (recover v))

theorem parallel_deletion_fails :
    (∀ j : Test, enough (fun k => k ≠ j)) ∧ ¬enough (fun _ => False) := by
  constructor
  · intro j
    rw [subsets]
    cases j <;> decide
  · rw [subsets]
    simp

/-- The status of the schedule changes when the direct test has been removed. -/
theorem schedule_changes_role :
    enough (fun j => j ≠ .schedule) ∧ enough (fun j => j ≠ .line) ∧
    ¬enough (fun j => j ≠ .line ∧ j ≠ .schedule) := by
  simp only [subsets]
  decide

def skew (w : World) : Rat :=
  match w with
  | (_,false) => 1/7
  | (false,true) => 2/7
  | (true,true) => 3/7
def mass (p : World → Rat) (a : Bool) :=
  total states (fun w => if s w = a then p w else 0)
def posterior (p : World → Rat) (a : Bool) := p (a,true) / mass p a

theorem dependent_zero_gain :
    total states skew = 1 ∧ mass skew false = 3/7 ∧ mass skew true = 4/7 ∧
    posterior skew false = 2/3 ∧ posterior skew true = 3/4 ∧
    posterior skew false ≠ posterior skew true ∧
    base skew l 1 1 = 2/7 ∧ post skew l 1 1 s = 2/7 := by decide +kernel

theorem loss_switch :
    base skew l 5 2 = 10/7 ∧ post skew l 5 2 s = 9/7 ∧
    base skew l 5 2 - post skew l 5 2 s = 1/7 := by decide +kernel

end Classroom

namespace Gates
def memory (a r q : Bool) := a && r && q
def visible (c o w j p k : Bool) := c && o && w && j && p && k

theorem recall_counterexample :
    memory true true true = true ∧ memory false true true = false ∧
    ¬(∀ a r q, memory a r q = false → r = false) := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  exact Bool.false_ne_true (h false true true rfl).symm

theorem recall_repaired (r : Bool) : memory true r true = r := by
  cases r <;> rfl

/-- The failed response alone already merges the two cases at stage zero. -/
theorem failure_at_entry :
    let u := (false,true,true)
    let v := (true,false,true)
    let report := fun w : Bool × Bool × Bool => memory w.1 w.2.1 w.2.2
    u.2.1 ≠ v.2.1 ∧ Trace.onset (Z := fun _ => Bool) (fun _ => report) u v 1 0 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i _
  exact iff_of_true rfl (Nat.zero_le i)

theorem opportunity_closed (c w j p k : Bool) : visible c false w j p k = false := by
  cases c <;> rfl

theorem selective_records :
    (1/2:Rat) * (1/2) = 1/4 ∧ (1/4:Rat) * 1 = 1/4 ∧ (1/2:Rat) ≠ 1/4 := by
  decide +kernel

/-- Keep the other gates visible and allow both target values at each setting.
    Every setting must be open for the product to identify the target globally. -/
def measured {U : Type} (g : U → Bool) (w : Bool × U) := (w.1 && g w.2,w.2)

theorem other_gates {U : Type} (g : U → Bool) :
    (∀ a b : Bool × U, measured g a = measured g b → a.1 = b.1) ↔
    (∀ u, g u = true) := by
  constructor
  · intro h u
    cases hh : g u with
    | true => rfl
    | false =>
      have bad := h (false,u) (true,u) (by simp [measured,hh])
      exact (Bool.false_ne_true bad).elim
  · intro h a b he
    simpa [measured,h] using congrArg Prod.fst he

/-- Test the connection between the product abstraction and the two examples. -/
theorem memory_split (a r q : Bool) : memory a r q = (r && (a && q)) := by
  cases a <;> cases r <;> cases q <;> rfl

theorem archive_split (c o w j p k : Bool) :
    visible c o w j p k = (c && (o && w && j && p && k)) := by
  simp only [visible,Bool.and_assoc]

/-- Enumerate all assignments to n other gates. -/
def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (vectors n).map (false :: ·) ++ (vectors n).map (true :: ·)

theorem vector_count (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vectors,List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem vector_membership (n : Nat) (xs : List Bool) :
    xs ∈ vectors n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [vectors]
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons x xs => cases x <;> simp [vectors,ih]

theorem vectors_nodup (n : Nat) : (vectors n).Nodup := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    rw [vectors,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h he => h (List.cons.inj he).2) ih
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h he => h (List.cons.inj he).2) ih
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp

theorem filter_partition {U : Type} (p : U → Bool) (xs : List U) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

def through (xs : List Bool) := xs.all (fun x => x)
theorem one_open (n : Nat) : ((vectors n).filter through).length = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [vectors,List.filter_append,List.filter_map,Function.comp_def,through] at *
    rw [show (List.filter (fun _ => false) (vectors n)) = [] from
      List.filter_eq_nil_iff.mpr (by simp)]
    rw [List.length_nil,Nat.zero_add]
    exact ih

def failures (n : Nat) (t : Bool) :=
  ((vectors n).filter (fun xs => !(t && through xs))).length

theorem fails_off (n : Nat) : failures n false = 2^n := by
  unfold failures
  rw [List.filter_eq_self.mpr (by simp)]
  exact vector_count n

theorem fails_on (n : Nat) : failures n true = 2^n - 1 := by
  have h := filter_partition through (vectors n)
  rw [vector_count,one_open] at h
  simpa [failures] using (show ((vectors n).filter (fun x => !through x)).length = 2^n-1 by omega)

/-- Each conflict pair has a unique orientation, from target false to true. -/
def conflictList (n : Nat) :=
  ((vectors n).filter (fun xs => !(false && through xs))).flatMap
    (fun u => ((vectors n).filter (fun xs => !(true && through xs))).map (fun v => (u,v)))

theorem pair_membership (n : Nat) (u v : List Bool) :
    (u,v) ∈ conflictList n ↔ u.length = n ∧ v.length = n ∧ through v = false := by
  simp [conflictList,List.mem_flatMap,vector_membership]

theorem pair_nodup (n : Nat) : (conflictList n).Nodup := by
  have clear (p : List Bool → Bool) : ((vectors n).filter p).Nodup :=
    List.Pairwise.filter p (vectors_nodup n)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) (clear _)
  · refine List.Pairwise.imp ?_ (clear _)
    intro a b ne x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => ne (congrArg Prod.fst e)

theorem rectangular_count {U V : Type} (xs : List U) (ys : List V) :
    (xs.flatMap (fun u => ys.map (fun v => (u,v)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem pair_count (n : Nat) :
    (conflictList n).length = 2^n * (2^n - 1) := by
  unfold conflictList
  rw [rectangular_count]
  change failures n false * failures n true = _
  rw [fails_off,fails_on]

theorem table_three :
    2*(vectors 2).length = 8 ∧ failures 2 false = 4 ∧ failures 2 true = 3 ∧
    (conflictList 2).length = 12 ∧ 2*(vectors 5).length = 64 ∧
    failures 5 false = 32 ∧ failures 5 true = 31 ∧ (conflictList 5).length = 992 := by
  simp only [pair_count,vector_count,fails_off,fails_on]
  decide

end Gates

namespace Political
def bit (b : Bool) : Nat := if b then 1 else 0
def speech (m g : Bool) : Prop := 2*bit m + 2*bit g > 1
theorem motives (m g : Bool) : speech m g ↔ m = true ∨ g = true := by
  cases m <;> cases g <;> simp [speech,bit]
theorem reward_only : speech false true ∧ speech true false ∧ speech true true := by
  simp only [motives]
  simp
theorem disinterest (m : Bool) : speech m false ↔ m = true := by simp [motives]
def extended (m g h : Bool) := 2*bit m + 2*bit g + 2*bit h > 1
theorem third_motive : extended false false true ∧ ¬speech false false := by
  simp [extended,speech,bit]
theorem franchise (i x : Bool) :
    (bit i * bit x ≠ bit i) ↔ (i = true ∧ x = false) := by
  cases i <;> cases x <;> simp [bit]

def summaryType : Nat → Type
  | 0 => Bool × Bool
  | _ + 1 => Bool

def summary : (i : Nat) → Bool × Bool → summaryType i
  | 0, w => w
  | _ + 1, w => w.1

/-- A reader projects (independence, qualification) to independence alone. -/
theorem loss_in_summary :
    let u := (true,true)
    let v := (true,false)
    (u.1 && u.2) ≠ (v.1 && v.2) ∧
      Trace.onset summary u v 1 1 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have cases_i : i = 0 ∨ i = 1 := by omega
  rcases cases_i with h | h <;> subst i
  · change (true,true) = (true,false) ↔ 1 ≤ (0 : Nat)
    decide
  · change true = true ↔ 1 ≤ (1 : Nat)
    decide
def net (b c a : Rat) : Rat := b - a*c
theorem threshold (b c a : Rat) (hc : 0 < c) :
    0 < net b c a ↔ a < b/c := by
  rw [Rat.lt_div_iff hc]
  unfold net
  grind
theorem break_even (b c : Rat) (hc : 0 < c) : net b c (b/c) = 0 := by
  unfold net
  rw [Rat.div_mul_cancel (by grind : c ≠ 0)]
  grind
theorem example_costs :
    net 40 100 (1/5) = 20 ∧ net 40 100 (2/5) = 0 ∧ net 40 100 (4/5) = -40 := by
  decide +kernel
theorem zero_cost_fails : ¬ (0 < net 40 0 0 ↔ (0:Rat) < 40/0) := by decide +kernel
end Political
end Perspective

namespace Perspective
namespace Checks

/-- Row costs are the losses for two possible actions in each of two cells. -/
theorem two_by_two (a b c d : Rat) :
    min (a+c) (b+d) - (min a b + min c d) = 0 ↔
    (a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c) := by
  simp only [Rat.min_def]
  split <;> split <;> split <;> grind

/-- Minimal total positive integer mass under strict preference for class one
    in both rows and a strict difference in posterior odds. -/
theorem mass_seven (a b c d : Nat)
    (ha : 0 < a) (hc : 0 < c) (h₁ : a < b) (h₂ : c < d)
    (hdiff : a*d ≠ b*c) : 7 ≤ a+b+c+d := by
  by_cases h : a+b+c+d < 7
  · have ea : a = 1 := by omega
    have eb : b = 2 := by omega
    have ec : c = 1 := by omega
    have ed : d = 2 := by omega
    simp [ea,eb,ec,ed] at hdiff
  · omega

/-- With the third motive absent the extended model reduces to equation (6). -/
theorem third_motive_conservative (m g : Bool) :
    Political.extended m g false ↔ Political.speech m g := by
  simp [Political.extended,Political.speech,Political.bit]

/-- A domain restriction can restore identification even when a gate can close.
    The closed value is permitted only with target false. -/
theorem constrained_gate (c o : Bool) (h : c = true → o = true) : (c && o) = c := by
  cases c <;> simp_all

/-- The single deletion error generalizes. If two sensors are perfect copies,
    either is redundant in the full set. Deleting both need not be safe. -/
theorem redundant_copies :
    (∀ j : Bool, resolves (fun (_ : Bool) => ()) id () (fun _ w => w) (fun k => k ≠ j)) ∧
    ¬resolves (fun (_ : Bool) => ()) id () (fun (_ : Bool) w => w) (fun _ => False) := by
  constructor
  · intro j u v _ _ he
    exact he (!j) (by cases j <;> decide)
  · intro h
    exact Bool.false_ne_true (h false true rfl rfl (by simp))
end Checks
end Perspective


/- Dependency audit for every named theorem. -/
#print axioms Perspective.unique_at
#print axioms Perspective.factorization
#print axioms Perspective.separation
#print axioms Perspective.sufficient_superset
#print axioms Perspective.delete_criterion
#print axioms Perspective.deterministic_reuse
#print axioms Perspective.Trace.recoding
#print axioms Perspective.Trace.merge_onset
#print axioms Perspective.Trace.unique_onset
#print axioms Perspective.best_attained
#print axioms Perspective.best_le
#print axioms Perspective.total_le
#print axioms Perspective.total_eq_iff
#print axioms Perspective.informed_le_action
#print axioms Perspective.value_nonnegative
#print axioms Perspective.value_zero_iff
#print axioms Perspective.total_plus
#print axioms Perspective.all_zero
#print axioms Perspective.swap_totals
#print axioms Perspective.single_hit
#print axioms Perspective.aggregate
#print axioms Perspective.finite_risk
#print axioms Perspective.Classroom.table_one
#print axioms Perspective.Classroom.joint_value
#print axioms Perspective.Classroom.recover
#print axioms Perspective.Classroom.subsets
#print axioms Perspective.Classroom.parallel_deletion_fails
#print axioms Perspective.Classroom.schedule_changes_role
#print axioms Perspective.Classroom.dependent_zero_gain
#print axioms Perspective.Classroom.loss_switch
#print axioms Perspective.Gates.recall_counterexample
#print axioms Perspective.Gates.recall_repaired
#print axioms Perspective.Gates.failure_at_entry
#print axioms Perspective.Gates.opportunity_closed
#print axioms Perspective.Gates.selective_records
#print axioms Perspective.Gates.other_gates
#print axioms Perspective.Gates.memory_split
#print axioms Perspective.Gates.archive_split
#print axioms Perspective.Gates.vector_count
#print axioms Perspective.Gates.vector_membership
#print axioms Perspective.Gates.vectors_nodup
#print axioms Perspective.Gates.filter_partition
#print axioms Perspective.Gates.one_open
#print axioms Perspective.Gates.fails_off
#print axioms Perspective.Gates.fails_on
#print axioms Perspective.Gates.pair_membership
#print axioms Perspective.Gates.pair_nodup
#print axioms Perspective.Gates.rectangular_count
#print axioms Perspective.Gates.pair_count
#print axioms Perspective.Gates.table_three
#print axioms Perspective.Political.motives
#print axioms Perspective.Political.reward_only
#print axioms Perspective.Political.disinterest
#print axioms Perspective.Political.third_motive
#print axioms Perspective.Political.franchise
#print axioms Perspective.Political.loss_in_summary
#print axioms Perspective.Political.threshold
#print axioms Perspective.Political.break_even
#print axioms Perspective.Political.example_costs
#print axioms Perspective.Political.zero_cost_fails
#print axioms Perspective.Checks.two_by_two
#print axioms Perspective.Checks.mass_seven
#print axioms Perspective.Checks.third_motive_conservative
#print axioms Perspective.Checks.constrained_gate
#print axioms Perspective.Checks.redundant_copies
