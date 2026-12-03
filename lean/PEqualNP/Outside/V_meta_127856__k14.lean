import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127856__k14

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => match Nat.beq m 0 with | true => [] | false => match Nat.beq (Nat.land m 1) 1 with | true => w :: maskWords ws (Nat.shiftRight m 1) | false => maskWords ws (Nat.shiftRight m 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 9478814428991271680
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
def insertWordF (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => match Nat.ble w h with | true => w :: h :: t | false => h :: insertWordF w t
theorem insertWordF_eq (w : Nat) (l : List Nat) : insertWordF w l = insertWord w l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [insertWordF, insertWord]
    cases hb : Nat.ble w h with
    | true =>
      have hle : w ≤ h := Nat.le_of_ble_eq_true hb
      simp [hle]
    | false =>
      have hnle : ¬(w ≤ h) := fun hle => by have := Nat.ble_eq_true_of_le hle; simp [hb] at this
      simp [hnle, ih]
def childFilter (a b : Nat) (ka kb : Bool) : List Nat → List Nat
  | [] => []
  | v :: vs =>
    match (ka || !Nat.beq v a) && (kb || !Nat.beq v b) with
    | true => v :: childFilter a b ka kb vs
    | false => childFilter a b ka kb vs
theorem childFilter_eq (a b : Nat) (ka kb : Bool) (l : List Nat) :
    childFilter a b ka kb l = l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)) := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have h1 : (ka || !Nat.beq v a) = ((v != a) || ka) := by
      have : (v != a) = !Nat.beq v a := rfl
      rw [this, Bool.or_comm]
    have h2 : (kb || !Nat.beq v b) = ((v != b) || kb) := by
      have : (v != b) = !Nat.beq v b := rfl
      rw [this, Bool.or_comm]
    simp only [childFilter, List.filter_cons, h1, h2]
    cases ((v != a) || ka) && ((v != b) || kb) <;> simp [ih]
def childF (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWordF w (childFilter a b ka kb l)
theorem childF_eq (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    childF l w a b ka kb = child l w a b ka kb := by
  simp [childF, child, insertWordF_eq, childFilter_eq]
def containsNat (z : Nat) : List Nat → Bool
  | [] => false
  | v :: vs => match Nat.beq z v with | true => true | false => containsNat z vs
theorem containsNat_eq (z : Nat) (l : List Nat) : containsNat z l = l.contains z := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have hbeq : (z == v) = Nat.beq z v := rfl
    simp only [containsNat, List.contains_cons, hbeq]
    cases Nat.beq z v <;> simp [ih]
def allowedF (d : Nat) (l : List Nat) (z : Nat) : Bool :=
  match Nat.beq z 0 with
  | true => false
  | false => match Nat.beq z d with
    | true => false
    | false => !containsNat z l
theorem allowedF_eq (d : Nat) (l : List Nat) (z : Nat) : allowedF d l z = allowed d l z := by
  have h0 : (z != 0) = !Nat.beq z 0 := rfl
  have hd : (z != d) = !Nat.beq z d := rfl
  simp only [allowedF, allowed, h0, hd, containsNat_eq]
  cases Nat.beq z 0 <;> cases Nat.beq z d <;> rfl
private theorem mem_insertWord {z x : Nat} {l : List Nat} (h : x ∈ insertWord z l) : x = z ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord] at h; exact Or.inl h
  | cons a t ih =>
    simp only [insertWord] at h
    split at h
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inl e
      | inr m => exact Or.inr m
    · cases List.mem_cons.mp h with
      | inl e => exact Or.inr (e ▸ List.mem_cons_self ..)
      | inr m =>
        cases ih m with
        | inl e => exact Or.inl e
        | inr mt => exact Or.inr (List.mem_cons_of_mem _ mt)
theorem insertWord_strictAsc {z : Nat} {l : List Nat} (hl : isStrictAsc l = true) (hni : z ∉ l) :
    isStrictAsc (insertWord z l) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [insertWord]
    split
    · rename_i hle
      have hne : z ≠ a := fun e => hni (e ▸ List.mem_cons_self ..)
      have hlt : z < a := Nat.lt_of_le_of_ne hle hne
      apply isStrictAsc_cons_of_lt_all _ hl
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact hlt
      | inr m => exact Nat.lt_trans hlt (isStrictAsc_lt_all hl x m)
    · rename_i hnle
      have hlt : a < z := Nat.lt_of_not_le hnle
      have ht_ni : z ∉ t := fun m => hni (List.mem_cons_of_mem _ m)
      apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl) ht_ni)
      intro x hx
      cases mem_insertWord hx with
      | inl e => subst e; exact hlt
      | inr m => exact isStrictAsc_lt_all hl x m
theorem filter_strictAsc (p : Nat → Bool) {l : List Nat} (hl : isStrictAsc l = true) :
    isStrictAsc (l.filter p) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    split
    · apply isStrictAsc_cons_of_lt_all _ (ih (isStrictAsc_tail hl))
      intro x hx
      exact isStrictAsc_lt_all hl x (List.mem_filter.mp hx).1
    · exact ih (isStrictAsc_tail hl)
theorem child_strictAsc {ws : List Nat} {z a b : Nat} {ka kb : Bool}
    (hl : isStrictAsc ws = true) (hz : z ∉ ws) : isStrictAsc (child ws z a b ka kb) = true :=
  insertWord_strictAsc (filter_strictAsc _ hl) (fun hm => hz (List.mem_filter.mp hm).1)
theorem allowed_not_mem {d z : Nat} {l : List Nat} (h : allowed d l z = true) : z ∉ l := by
  simp only [allowed, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro hm
  have hc : l.contains z = true := List.contains_iff_mem.mpr hm
  rw [hc] at h
  cases h.2
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def bitAt (w r : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight w r) 1) 1
theorem bitAt_eq (w r : Nat) : bitAt w r = w.testBit r := by
  simp [bitAt, Nat.testBit]; rfl
def successiveDropsF (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => Nat.add (match bitAt out r && !bitAt out q with | true => 1 | false => 0) (successiveDropsF out q rest)
theorem successiveDropsF_eq (out r : Nat) (xs : List Nat) : successiveDropsF out r xs = successiveDrops out r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons q rest ih =>
    simp only [successiveDropsF, successiveDrops, bitAt_eq, ih]
    cases out.testBit r && !out.testBit q <;> rfl
def rowLeBF : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!bitAt w r || bitAt w q) && rowLeBF ws r q
def chainBF (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => bitAt d r
  | q :: xs => bitAt d r && rowLeBF ws r q && chainBF d ws q xs
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
theorem rowLeBF_eq (ws : List Nat) (r q : Nat) : rowLeBF ws r q = rowLeB ws r q := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [rowLeBF, rowLeB, bitAt_eq, ih]
theorem chainBF_eq (d : Nat) (ws : List Nat) (r : Nat) (xs : List Nat) : chainBF d ws r xs = chainB d ws r xs := by
  induction xs generalizing r with
  | nil => simp only [chainBF, chainB, bitAt_eq]
  | cons q xs ih => simp only [chainBF, chainB, bitAt_eq, rowLeBF_eq, ih]
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
def rowsF (w : Nat) : Nat := Nat.mul rowGrid (Nat.land w full)
def colsF (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul diagonalGrid (Nat.land w full)) rowGrid) full
theorem rowsF_eq (w : Nat) : rowsF w = rows w := rfl
theorem colsF_eq (w : Nat) : colsF w = cols w := rfl
def variesF (scope w : Nat) : Bool :=
  let yes := Nat.land scope w
  match Nat.beq yes 0 with
  | true => false
  | false => match Nat.beq yes scope with | true => false | false => true
private theorem variesF_eq (scope w : Nat) : variesF scope w = varies scope w := by
  have h0 : (Nat.land scope w != 0) = !Nat.beq (Nat.land scope w) 0 := rfl
  have hs : (Nat.land scope w != scope) = !Nat.beq (Nat.land scope w) scope := rfl
  simp only [variesF, varies]
  change (match Nat.beq (Nat.land scope w) 0 with | true => false | false => match Nat.beq (Nat.land scope w) scope with | true => false | false => true) = ((Nat.land scope w != 0) && (Nat.land scope w != scope))
  rw [h0, hs]
  cases Nat.beq (Nat.land scope w) 0 <;> cases Nat.beq (Nat.land scope w) scope <;> rfl
def sensorEdgeF (a b : Nat × Nat) : Bool :=
  let shared := Nat.land a.2 b.2
  variesF shared a.1 || variesF shared b.1
private theorem sensorEdgeF_eq (a b : Nat × Nat) : sensorEdgeF a b = sensorEdge a b := by
  simp only [sensorEdgeF, sensorEdge, variesF_eq]; rfl
def polarityPartF (m : Nat) (pos : Bool) : Nat :=
  match pos with | true => Nat.land m target | false => Nat.xor m (Nat.land m target)
private theorem polarityPartF_eq (m : Nat) (pos : Bool) : polarityPartF m pos = polarityPart m pos := by
  cases pos <;> rfl
def bothSignsF (w m : Nat) : Bool :=
  variesF (polarityPartF m true) w || variesF (polarityPartF m false) w
private theorem bothSignsF_eq (w m : Nat) : bothSignsF w m = bothSigns w m := by
  simp only [bothSignsF, bothSigns, variesF_eq, polarityPartF_eq]
def allEdgeF (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdgeF a b && allEdgeF a bs
private theorem allEdgeF_eq (a : Nat × Nat) (bs : List (Nat × Nat)) : allEdgeF a bs = allEdge a bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [allEdgeF, allEdge, sensorEdgeF_eq, ih]
def allPairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdgeF a rest && allPairsF rest
private theorem allPairsF_eq (xs : List (Nat × Nat)) : allPairsF xs = allPairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allPairsF, allPairs, allEdgeF_eq, ih]
def allBinatePairsF : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSignsF a.1 a.2 && allEdgeF a rest && allBinatePairsF rest
private theorem allBinatePairsF_eq (xs : List (Nat × Nat)) : allBinatePairsF xs = allBinatePairs xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [allBinatePairsF, allBinatePairs, bothSignsF_eq, allEdgeF_eq, ih]
def collapse66 (x : Nat) : Nat :=
  let a := Nat.lor x (Nat.shiftRight x 66)
  let b := Nat.lor a (Nat.shiftRight a 132)
  let c := Nat.lor b (Nat.shiftRight b 264)
  let d := Nat.lor c (Nat.shiftRight c 528)
  let e := Nat.lor d (Nat.shiftRight d 1056)
  Nat.lor e (Nat.shiftRight e 2112)
private theorem collapse66_eq (x : Nat) : collapse66 x = collapse 66 6 x := rfl
private theorem lor_comm (a b : Nat) : a ||| b = b ||| a :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_comm]
private theorem lor_assoc (a b c : Nat) : (a ||| b) ||| c = a ||| (b ||| c) :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or, Bool.or_assoc]
private theorem lor_left_comm (a b c : Nat) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← lor_assoc, lor_comm a b, lor_assoc]
def orAll : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| orAll ps
private theorem except_eq_orAll {i : Nat} {ds : List (Nat × Nat)} (h : ∀ p ∈ ds, p.1 ≠ i) :
    except i ds = orAll ds := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have hne : (p.1 == i) = false := beq_false_of_ne (h p (List.mem_cons_self ..))
    simp only [except, orAll, hne, Bool.false_eq_true, ite_false]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
def DifValid (ds : List (Nat × Nat)) : Prop := ∀ p ∈ ds, p.2 = rows p.1 ^^^ cols p.1
theorem difTable_valid (ws : List Nat) : DifValid (difTable ws) := by
  induction ws with
  | nil => intro p hp; cases hp
  | cons w ws ih =>
    intro p hp
    cases List.mem_cons.mp hp with
    | inl e => subst e; rfl
    | inr m => exact ih p m
def skipLt (w : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ps => match Nat.blt p.1 w with | true => skipLt w ps | false => p :: ps
private theorem skipLt_valid (w : Nat) {ps : List (Nat × Nat)} (h : DifValid ps) : DifValid (skipLt w ps) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    simp only [skipLt]
    split
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    · exact h
def mergeSplitMask : List (Nat × Nat) → List Nat → Nat → Nat × List (Nat × Nat)
  | _, [], _ => (0, [])
  | pds, w :: ws, m =>
    match skipLt w pds with
    | (pw, pd) :: ps =>
      match Nat.beq pw w with
      | true =>
        let r := mergeSplitMask ps ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, pd) :: r.2) | false => (Nat.lor r.1 pd, r.2)
      | false =>
        let d := Nat.xor (rows w) (cols w)
        let r := mergeSplitMask ((pw, pd) :: ps) ws (Nat.shiftRight m 1)
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
    | [] =>
      let d := Nat.xor (rows w) (cols w)
      let r := mergeSplitMask [] ws (Nat.shiftRight m 1)
      match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2)
private theorem mergeSplitMask_step {pds : List (Nat × Nat)} (hp : DifValid pds) (w : Nat) (ws : List Nat) (m : Nat) :
    ∃ pds', DifValid pds' ∧
      mergeSplitMask pds (w :: ws) m =
        let r := mergeSplitMask pds' ws (Nat.shiftRight m 1)
        let d := rows w ^^^ cols w
        match Nat.beq (Nat.land m 1) 1 with | true => (r.1, (w, d) :: r.2) | false => (Nat.lor r.1 d, r.2) := by
  have hsv := skipLt_valid w hp
  cases hsk : skipLt w pds with
  | nil => exact ⟨[], (fun _ h => nomatch h), by simp [mergeSplitMask, hsk]⟩
  | cons p ps =>
    rcases p with ⟨pw, pd⟩
    cases heq : Nat.beq pw w with
    | true =>
      have hpw : pw = w := Nat.eq_of_beq_eq_true heq
      have hpd : pd = rows w ^^^ cols w := by
        rw [← hpw]; exact hsv (pw, pd) (hsk ▸ List.mem_cons_self ..)
      exact ⟨ps, (fun q hq => hsv q (hsk ▸ List.mem_cons_of_mem _ hq)), by simp [mergeSplitMask, hsk, heq, hpd]⟩
    | false =>
      exact ⟨(pw, pd) :: ps, (hsk ▸ hsv), by simp [mergeSplitMask, hsk, heq]⟩
private theorem maskWords_zero (ws : List Nat) : maskWords ws 0 = [] := by
  cases ws <;> rfl
private theorem mergeSplitMask_spec {ws : List Nat} (hnd : ws.Nodup) :
    ∀ {pds : List (Nat × Nat)} (_hp : DifValid pds) (m : Nat),
      let r := mergeSplitMask pds ws m
      r.2.map Prod.fst = maskWords ws m ∧
      r.1 ||| orAll r.2 = orAll (difTable ws) ∧
      ∀ i ∈ maskWords ws m, r.1 ||| except i r.2 = except i (difTable ws) := by
  induction ws with
  | nil =>
    intro pds _ m
    exact ⟨rfl, by simp [mergeSplitMask, orAll, difTable], fun _ hi => nomatch hi⟩
  | cons w ws ih =>
    intro pds hp m
    obtain ⟨hw_ni, hnd_ws⟩ := List.nodup_cons.mp hnd
    obtain ⟨pds', hp', hstep⟩ := mergeSplitMask_step hp w ws m
    obtain ⟨ih_map, ih_or, ih_ex⟩ := ih hnd_ws hp' (Nat.shiftRight m 1)
    let r' := mergeSplitMask pds' ws (Nat.shiftRight m 1)
    let d := rows w ^^^ cols w
    rw [hstep]
    change
      let r := match Nat.beq (Nat.land m 1) 1 with | true => (r'.1, (w, d) :: r'.2) | false => (Nat.lor r'.1 d, r'.2)
      r.2.map Prod.fst = maskWords (w :: ws) m ∧
      r.1 ||| orAll r.2 = orAll (difTable (w :: ws)) ∧
      ∀ i ∈ maskWords (w :: ws) m, r.1 ||| except i r.2 = except i (difTable (w :: ws))
    cases hbit : Nat.beq (Nat.land m 1) 1 with
    | true =>
      have hm0 : Nat.beq m 0 = false := by
        cases hm : Nat.beq m 0 with
        | false => rfl
        | true => have h0 : m = 0 := Nat.eq_of_beq_eq_true hm; subst h0; simp at hbit
      simp only [maskWords, hm0, hbit, List.map_cons, orAll, difTable]
      refine ⟨congrArg (w :: ·) ih_map, ?_, ?_⟩
      · rw [lor_left_comm, ih_or]
      · intro i hi
        cases List.mem_cons.mp hi with
        | inl ei =>
          subst i
          simp only [except, beq_self_eq_true, ite_true]
          have hni_r : ∀ p ∈ r'.2, p.1 ≠ w := fun p hp' hpw =>
            hw_ni (maskWords_sub w (ih_map ▸ List.mem_map.mpr ⟨p, hp', hpw⟩))
          have hni_d : ∀ p ∈ difTable ws, p.1 ≠ w := fun p hp' hpw => by
            rw [difTable_eq] at hp'
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp'
            exact hw_ni (hpw ▸ hu)
          rw [except_eq_orAll hni_r, except_eq_orAll hni_d, ih_or]
        | inr mi =>
          have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
          have hbf : (w == i) = false := beq_false_of_ne hne
          simp only [except, hbf, Bool.false_eq_true, ite_false]
          rw [lor_left_comm, ih_ex i mi]
    | false =>
      simp only [difTable, orAll]
      have hmw : maskWords (w :: ws) m = maskWords ws (Nat.shiftRight m 1) := by
        simp only [maskWords]
        cases hm0 : Nat.beq m 0 with
        | true =>
          have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
          subst h0
          exact (maskWords_zero ws).symm
        | false => simp only [hbit]
      rw [hmw]
      refine ⟨ih_map, ?_, ?_⟩
      · change (r'.1 ||| d) ||| orAll r'.2 = d ||| orAll (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_or]
      · intro i mi
        have hne : w ≠ i := fun h => hw_ni (h ▸ maskWords_sub i mi)
        have hbf : (w == i) = false := beq_false_of_ne hne
        simp only [except, hbf, Bool.false_eq_true, ite_false]
        change (r'.1 ||| d) ||| except i r'.2 = d ||| except i (difTable ws)
        rw [lor_comm r'.1 d, lor_assoc, ih_ex i mi]
def sensFrom (pt out : Nat) : List (Nat × Nat) → Nat × List (Nat × Nat)
  | [] => (0, [])
  | (w, d) :: rest =>
    let (suf, acc) := sensFrom pt (Nat.lor out d) rest
    let ex := Nat.lor out suf
    (Nat.lor d suf, (w, Nat.land (collapse66 (Nat.xor pt (Nat.land pt ex))) full) :: acc)
private theorem sensFrom_spec {ins ds : List (Nat × Nat)} (hnd : (ins.map Prod.fst).Nodup) :
    ∀ {out : Nat} (_h : ∀ p ∈ ins, out ||| except p.1 ins = except p.1 ds),
      (sensFrom pairTargets out ins).1 = orAll ins ∧
      (sensFrom pairTargets out ins).2 = sensList ds (ins.map Prod.fst) := by
  induction ins with
  | nil => intro out _; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    rcases p with ⟨w, d⟩
    intro out h
    obtain ⟨hw_ni, hnd_r⟩ := List.nodup_cons.mp hnd
    have hrest : ∀ q ∈ rest, (out ||| d) ||| except q.1 rest = except q.1 ds := by
      intro q hq
      have hne : w ≠ q.1 := fun heq => hw_ni (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hbf : (w == q.1) = false := beq_false_of_ne hne
      have h1 := h q (List.mem_cons_of_mem _ hq)
      simp only [except, hbf, Bool.false_eq_true, ite_false] at h1
      rw [lor_assoc, h1]
    obtain ⟨ih1, ih2⟩ := ih hnd_r hrest
    have hni_r : ∀ q ∈ rest, q.1 ≠ w := fun q hq heq => hw_ni (List.mem_map.mpr ⟨q, hq, heq⟩)
    have hex_w : out ||| orAll rest = except w ds := by
      have h0 := h (w, d) (List.mem_cons_self ..)
      simp only [except, beq_self_eq_true, ite_true] at h0
      rw [← except_eq_orAll hni_r, h0]
    simp only [sensFrom, orAll, sensList, List.map_cons]
    change (d ||| (sensFrom pairTargets (out ||| d) rest).1 = d ||| orAll rest) ∧
      ((w, collapse66 (pairTargets ^^^ (pairTargets &&& (out ||| (sensFrom pairTargets (out ||| d) rest).1))) &&& full) :: (sensFrom pairTargets (out ||| d) rest).2 = (w, sensitive ds w) :: sensList ds (rest.map Prod.fst))
    rw [ih1, ih2, hex_w, collapse66_eq]
    exact ⟨rfl, rfl⟩
def matrixCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  Nat.blt (Nat.add budget 2) (Nat.add ws.length ins.length) && allPairsF (sensFrom pt out ins).2
def binateCliqueF (pt : Nat) (pds : List (Nat × Nat)) (ws : List Nat) (mask budget : Nat) : Bool :=
  let (out, ins) := mergeSplitMask pds ws mask
  match ins with
  | [] => false
  | _ :: _ => Nat.blt (Nat.add budget 1) (Nat.add ws.length ins.length) && allBinatePairsF (sensFrom pt out ins).2
private theorem matrixCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    matrixCliqueF pairTargets pds ws mask budget = matrixCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [matrixCliqueF, matrixCliqueM, hnd, Bool.true_and, allPairsF_eq, hlen, hsens, hmap]
  rfl
private theorem binateCliqueF_eq {pds : List (Nat × Nat)} (hp : DifValid pds) {ws : List Nat} (hnd : isStrictAsc ws = true) (mask budget : Nat) :
    binateCliqueF pairTargets pds ws mask budget = binateCliqueM ws mask budget := by
  have nd := isStrictAsc_nodup hnd
  obtain ⟨hmap, _, hex⟩ := mergeSplitMask_spec nd hp mask
  have hnd_ins : ((mergeSplitMask pds ws mask).2.map Prod.fst).Nodup := by
    rw [hmap]; exact isStrictAsc_nodup (maskWords_strictAsc hnd)
  have hall : ∀ p ∈ (mergeSplitMask pds ws mask).2,
      (mergeSplitMask pds ws mask).1 ||| except p.1 (mergeSplitMask pds ws mask).2 = except p.1 (difTable ws) := by
    intro p hp'
    exact hex p.1 (hmap ▸ List.mem_map.mpr ⟨p, hp', rfl⟩)
  obtain ⟨_, hsens⟩ := sensFrom_spec hnd_ins hall
  have hlen : (mergeSplitMask pds ws mask).2.length = (maskWords ws mask).length := by
    rw [← hmap, List.length_map]
  simp only [binateCliqueF, binateCliqueM, hnd, Bool.and_true, allBinatePairsF_eq]
  cases hins : (mergeSplitMask pds ws mask).2 with
  | nil =>
    have hmw : maskWords ws mask = [] := by rw [← hmap, hins]; rfl
    simp [hmw]
  | cons a rest =>
    have hmw : maskWords ws mask = a.1 :: rest.map Prod.fst := by rw [← hmap, hins]; rfl
    have hlen' : (a :: rest).length = (a.1 :: rest.map Prod.fst).length := by simp
    rw [hins] at hsens
    simp only [hmw, List.isEmpty_cons, Bool.not_false, Bool.true_and]
    rw [hsens, hlen']
    rfl
theorem matrixCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : matrixCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  matrixCliqueM_sound (matrixCliqueF_eq hp hnd mask s.bin ▸ pass)
theorem binateCliqueF_sound {pds : List (Nat × Nat)} {s : State} {mask : Nat}
    (hp : DifValid pds) (hnd : isStrictAsc s.words = true) (pass : binateCliqueF pairTargets pds s.words mask s.bin = true) : ¬Possible full target s :=
  binateCliqueM_sound (binateCliqueF_eq hp hnd mask s.bin ▸ pass)
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateCliqueM (rootState 9 u).words 59 (rootState 9 u).bin = true := by
      change Matrix.binateCliqueM roots 59 9 = true
      decide +kernel
    exact Matrix.binateCliqueM_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 16) (xs := [50, 51, 59]) run (by decide +kernel)
    have two : successiveDrops target 16 [50, 51, 59] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 10 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
def gateOutF (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  match conj with | true => Nat.land (Nat.land a b) d | false => Nat.land (Nat.lor a b) d
theorem gateOutF_eq (d : Nat) (conj : Bool) (a b : Nat) : gateOutF d conj a b = gateOut d conj a b := by
  cases conj <;> rfl
def inverterF (d a : Nat) : Nat := Nat.xor d (Nat.land d a)
theorem inverterF_eq (d a : Nat) : inverterF d a = inverter d a := rfl
def failureMaskF (mono : Bool) (pos neg : Nat) : Nat :=
  match mono with | true => Nat.xor pos (Nat.land pos neg) | false => Nat.xor pos neg
theorem failureMaskF_eq (mono : Bool) (pos neg : Nat) : failureMaskF mono pos neg = failureMask mono pos neg := by
  cases mono <;> rfl
def maskF (mode : Bool) (w : Nat) : Nat := failureMaskF mode (Matrix.rowsF w) (Matrix.colsF w)
theorem maskF_eq (mode : Bool) (w : Nat) : maskF mode w = mask mode w := failureMaskF_eq mode _ _
def bankF (mode : Bool) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, maskF mode w) :: bankF mode ws
theorem bankF_eq (mode : Bool) (ws : List Nat) : bankF mode ws = bank mode ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [bankF, bank, maskF_eq, ih]
def restCombine (a b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | p :: ps =>
    match Nat.beq p.1 a with
    | true => restCombine a b ps
    | false => match Nat.beq p.1 b with
      | true => restCombine a b ps
      | false =>
        let (cnt, msk) := restCombine a b ps
        (Nat.add cnt 1, Nat.lor p.2 msk)
theorem restCombine_eq (a b : Nat) (ds : List (Nat × Nat)) :
    restCombine a b ds = ((rest ds a b).length, combine (rest ds a b)) := by
  induction ds with
  | nil => rfl
  | cons p ps ih =>
    have ha : (p.1 != a) = !Nat.beq p.1 a := rfl
    have hb : (p.1 != b) = !Nat.beq p.1 b := rfl
    simp only [rest] at ih
    simp only [restCombine, rest, List.filter_cons, ha, hb]
    cases Nat.beq p.1 a with
    | true => simpa using ih
    | false =>
      cases Nat.beq p.1 b with
      | true => simpa using ih
      | false =>
        simp only [Bool.not_false, Bool.and_self, ite_true, List.length_cons, combine, List.foldr_cons]
        rw [ih]
        rfl
def reserveF (pred : Bool) (x : Nat) := match pred with | true => x | false => 0
theorem reserveF_eq (pred : Bool) (x : Nat) : reserveF pred x = reserve pred x := by cases pred <;> rfl
def countF (n : Nat) (a b : Nat) (ka kb : Bool) :=
  Nat.add (Nat.add (Nat.add n 1) (ka && (!Nat.beq a b || kb)).toNat) (kb && !Nat.beq a b).toNat
theorem countF_eq (n a b : Nat) (ka kb : Bool) : countF n a b ka kb = count n a b ka kb := rfl
def flagsMaskF (base zmask amask bmask : Nat) (ka kb : Bool) :=
  Nat.lor (Nat.lor (Nat.lor base zmask) (reserveF ka amask)) (reserveF kb bmask)
theorem flagsMaskF_eq (base zmask amask bmask : Nat) (ka kb : Bool) :
    flagsMaskF base zmask amask bmask ka kb = flagsMask base zmask amask bmask ka kb := by
  simp only [flagsMaskF, flagsMask, reserveF_eq]; rfl
def bothFlagsF : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def oneFlagsF : List (Bool × Bool) := [(false,false),(true,true)]
theorem bothFlagsF_eq : bothFlagsF = bothFlags := rfl
theorem oneFlagsF_eq : oneFlagsF = oneFlags := rfl
def flagsAuxF (st : Nat) (ws : List Nat) (bin inv tlen base zm : Nat) (a b : Nat × Nat) (z : Nat) (nd : Bool) : List (Bool × Bool) → List State
  | [] => []
  | k :: ks =>
    match nd && Nat.blt (Nat.add bin 1) (countF tlen a.1 b.1 k.1 k.2) with
    | true => flagsAuxF st ws bin inv tlen base zm a b z nd ks
    | false =>
      match Nat.beq (Nat.land st (flagsMaskF base zm a.2 b.2 k.1 k.2)) st with
      | false => flagsAuxF st ws bin inv tlen base zm a b z nd ks
      | true => ⟨childF ws z a.1 b.1 k.1 k.2, bin, inv⟩ :: flagsAuxF st ws bin inv tlen base zm a b z nd ks
theorem flagsAuxF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsAuxF Matrix.sparseTarget ws bin inv (rest ds a.1 b.1).length (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a b z (isStrictAsc ws) pairs =
    flags ws bin inv ds a b z pairs := by
  induction pairs with
  | nil => rfl
  | cons k ks ih =>
    simp only [flagsAuxF, flags, List.filterMap_cons, countF_eq, flagsMaskF_eq, childF_eq] at ih ⊢
    cases h1 : (isStrictAsc ws && Nat.blt (bin + 1) (count (rest ds a.1 b.1).length a.1 b.1 k.1 k.2)) with
    | true => simpa [h1] using ih
    | false =>
      have hne : ((Matrix.sparseTarget &&& flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2) != Matrix.sparseTarget) =
          !Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget := rfl
      cases h2 : Nat.beq (Nat.land Matrix.sparseTarget (flagsMask (combine (rest ds a.1 b.1)) (mask (inv == 0) z) a.2 b.2 k.1 k.2)) Matrix.sparseTarget with
      | false =>
        simp only [h2, hne, Bool.not_false, ite_true]
        exact ih
      | true =>
        simp only [h2, hne, Bool.not_true]
        exact congrArg _ ih
def flagsF (st : Nat) (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (nd : Bool) (pairs : List (Bool × Bool)) : List State :=
  let (tlen, base) := restCombine a.1 b.1 ds
  let zm := maskF (Nat.beq inv 0) z
  flagsAuxF st ws bin inv tlen base zm a b z nd pairs
theorem flagsF_eq (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat) (pairs : List (Bool × Bool)) :
    flagsF Matrix.sparseTarget ws bin inv ds a b z (isStrictAsc ws) pairs = flags ws bin inv ds a b z pairs := by
  simp only [flagsF, restCombine_eq, maskF_eq]
  exact flagsAuxF_eq ws bin inv ds a b z pairs
private theorem flagsAuxF_strictAsc {st : Nat} {ws : List Nat} {bin inv tlen base zm : Nat} {a b : Nat × Nat} {z : Nat} {nd : Bool} {pairs : List (Bool × Bool)}
    (hord : isStrictAsc ws = true) (hz : z ∉ ws) : ∀ t ∈ flagsAuxF st ws bin inv tlen base zm a b z nd pairs, isStrictAsc t.words = true := by
  induction pairs with
  | nil => intro t ht; cases ht
  | cons k ks ih =>
    intro t ht
    simp only [flagsAuxF] at ht
    split at ht
    · exact ih t ht
    · split at ht
      · exact ih t ht
      · cases List.mem_cons.mp ht with
        | inl e => subst e; simpa [childF_eq] using child_strictAsc hord hz
        | inr m => exact ih t m
def unaryLoop (st : Nat) (ws : List Nat) (bin u : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest =>
    let z := inverterF full a.1
    let cur := match allowedF full ws z with | true => flagsF st ws bin u ds a a z nd oneFlagsF | false => []
    cur ++ unaryLoop st ws bin u nd ds rest
theorem unaryLoop_eq (ws : List Nat) (bin u : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    show (match allowedF full ws (inverterF full a.1) with
      | true => flagsF Matrix.sparseTarget ws bin u ds a a (inverterF full a.1) (isStrictAsc ws) oneFlagsF
      | false => []) ++ unaryLoop Matrix.sparseTarget ws bin u (isStrictAsc ws) ds rest =
      (if allowed full ws (inverter full a.1) then flags ws bin u ds a a (inverter full a.1) oneFlags else []) ++
      rest.flatMap (fun a => let z := inverter full a.1; if allowed full ws z then flags ws bin u ds a a z oneFlags else [])
    rw [inverterF_eq, allowedF_eq, oneFlagsF_eq, flagsF_eq, ih]
    cases allowed full ws (inverter full a.1) <;> rfl
private theorem unaryLoop_strictAsc {st : Nat} {ws : List Nat} {bin u : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ unaryLoop st ws bin u nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [unaryLoop, List.mem_append] at ht
    cases ht with
    | inl h1 =>
      cases hal : allowedF full ws (inverterF full a.1) with
      | false => simp [hal] at h1
      | true =>
        simp only [hal] at h1
        rw [allowedF_eq] at hal
        exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
    | inr h2 => exact ih t h2
def binInner (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) (a : Nat × Nat) : List (Nat × Nat) → List State
  | [] => []
  | b :: rest =>
    match Nat.blt b.1 a.1 with
    | false => binInner st ws b1 inv nd ds a rest
    | true =>
      let z0 := gateOutF full false a.1 b.1
      let c0 := match allowedF full ws z0 with | true => flagsF st ws b1 inv ds a b z0 nd bothFlagsF | false => []
      let z1 := gateOutF full true a.1 b.1
      let c1 := match allowedF full ws z1 with | true => flagsF st ws b1 inv ds a b z1 nd bothFlagsF | false => []
      c0 ++ c1 ++ binInner st ws b1 inv nd ds a rest
theorem binInner_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (a : Nat × Nat) (xs : List (Nat × Nat)) :
    binInner Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds a xs =
    xs.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else []) := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [binInner, List.flatMap_cons, ih]
    cases hlt : Nat.blt b.1 a.1 with
    | false =>
      have hnlt : ¬(b.1 < a.1) := fun h => Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le h))
      simp [hnlt]
    | true =>
      have hlt' : b.1 < a.1 := blt_lt hlt
      dsimp only
      simp only [hlt', ite_true, keepFlags, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        gateOutF_eq, allowedF_eq, bothFlagsF_eq, flagsF_eq]
      cases allowed full ws (gateOut full false a.1 b.1) <;> cases allowed full ws (gateOut full true a.1 b.1) <;> simp [List.append_assoc]
private theorem binInner_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)} {a : Nat × Nat}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binInner st ws b1 inv nd ds a xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons b rest ih =>
    intro t ht
    simp only [binInner] at ht
    cases hlt : Nat.blt b.1 a.1 with
    | false => simp only [hlt] at ht; exact ih t ht
    | true =>
      simp only [hlt, List.mem_append] at ht
      rcases ht with (h0 | h1) | h2
      · cases hal : allowedF full ws (gateOutF full false a.1 b.1) with
        | false => simp [hal] at h0
        | true =>
          simp only [hal] at h0
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h0
      · cases hal : allowedF full ws (gateOutF full true a.1 b.1) with
        | false => simp [hal] at h1
        | true =>
          simp only [hal] at h1
          rw [allowedF_eq] at hal
          exact flagsAuxF_strictAsc hord (allowed_not_mem hal) t h1
      · exact ih t h2
def binOuter (st : Nat) (ws : List Nat) (b1 inv : Nat) (nd : Bool) (ds : List (Nat × Nat)) : List (Nat × Nat) → List State
  | [] => []
  | a :: rest => binInner st ws b1 inv nd ds a ds ++ binOuter st ws b1 inv nd ds rest
theorem binOuter_eq (ws : List Nat) (b1 inv : Nat) (ds : List (Nat × Nat)) (xs : List (Nat × Nat)) :
    binOuter Matrix.sparseTarget ws b1 inv (isStrictAsc ws) ds xs =
    xs.flatMap (fun a => ds.flatMap (fun b => if b.1 < a.1 then keepFlags.flatMap (fun op => let z := gateOut full op a.1 b.1; if allowed full ws z then flags ws b1 inv ds a b z bothFlags else []) else [])) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [binOuter, List.flatMap_cons, binInner_eq, ih]
private theorem binOuter_strictAsc {st : Nat} {ws : List Nat} {b1 inv : Nat} {nd : Bool} {ds xs : List (Nat × Nat)}
    (hord : isStrictAsc ws = true) : ∀ t ∈ binOuter st ws b1 inv nd ds xs, isStrictAsc t.words = true := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons a rest ih =>
    intro t ht
    simp only [binOuter, List.mem_append] at ht
    cases ht with
    | inl h1 => exact binInner_strictAsc hord t h1
    | inr h2 => exact ih t h2
def childrenF (s : State) : List State :=
  let st := Matrix.sparseTarget
  let nd := isStrictAsc s.words
  (match s.inv with
   | 0 => []
   | u+1 =>
     let ds := bankF (Nat.beq u 0) s.words
     unaryLoop st s.words s.bin u nd ds ds) ++
  (match s.bin with
   | 0 => []
   | b1+1 =>
     let ds := bankF (Nat.beq s.inv 0) s.words
     binOuter st s.words b1 s.inv nd ds ds)
theorem childrenF_eq (s : State) : childrenF s = children s := by
  simp only [childrenF, children]
  congr 1
  · cases hs : s.inv with
    | zero => rfl
    | succ u =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact unaryLoop_eq s.words s.bin u (bank (u == 0) s.words) (bank (u == 0) s.words)
  · cases hs : s.bin with
    | zero => rfl
    | succ b1 =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, bankF_eq]
      exact binOuter_eq s.words b1 s.inv (bank (s.inv == 0) s.words) (bank (s.inv == 0) s.words)
theorem completeF {s : State} (pos : Possible full target s) :
    doneAt target s = true ∨ ∃ t ∈ childrenF s, Possible full target t := by
  rw [childrenF_eq]
  exact complete pos
theorem childrenF_strictAsc {s : State} (hord : isStrictAsc s.words = true) :
    ∀ t ∈ childrenF s, isStrictAsc t.words = true := by
  intro t ht
  simp only [childrenF, List.mem_append] at ht
  cases ht with
  | inl h1 =>
    cases hs : s.inv with
    | zero => simp [hs] at h1
    | succ u => simp only [hs] at h1; exact unaryLoop_strictAsc hord t h1
  | inr h2 =>
    cases hs : s.bin with
    | zero => simp [hs] at h2
    | succ b1 => simp only [hs] at h2; exact binOuter_strictAsc hord t h2
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def pAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => pAux (Nat.lor (Nat.shiftLeft acc 64) w) ws
def p (ws : List Nat) : Nat := pAux 0 ws
inductive T8 where
  | z
  | l (v : Nat)
  | n (a0 a1 a2 a3 a4 a5 a6 a7 : T8)
def T8.get : T8 → Nat → Nat
  | T8.z, _ => 0
  | T8.l v, _ => v
  | T8.n a0 a1 a2 a3 a4 a5 a6 a7, i =>
    let j := Nat.shiftRight i 3
    match Nat.beq (Nat.land i 4) 0 with
    | true =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a0 j | false => T8.get a1 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a2 j | false => T8.get a3 j
    | false =>
      match Nat.beq (Nat.land i 2) 0 with
      | true => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a4 j | false => T8.get a5 j
      | false => match Nat.beq (Nat.land i 1) 0 with | true => T8.get a6 j | false => T8.get a7 j
abbrev Z := T8.z
abbrev L := T8.l
abbrev N := T8.n
structure Codebook where
  lengths : List Nat
  symbols : T8
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => Nat.land v 63 :: extractRows k (Nat.shiftRight v 6)
def packedHint (pt : Nat) (pds : List (Nat × Nat)) (s : State) (code : Nat) : Bool :=
  let tag := Nat.land code 3
  match Nat.beq tag 1 with
  | true => Matrix.matrixCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
  | false =>
    match Nat.beq tag 3 with
    | true => Matrix.binateCliqueF pt pds s.words (Nat.shiftRight code 2) s.bin
    | false =>
      let p2 := Nat.shiftLeft 1 s.inv
      let rs := extractRows (Nat.add p2 p2) (Nat.shiftRight code 2)
      chainBF full s.words (rs.headD 0) rs.tail && Nat.ble p2 (successiveDropsF target (rs.headD 0) rs.tail)
theorem packedHint_sound {pds : List (Nat × Nat)} {s : State} {code : Nat} (hv : Matrix.DifValid pds) (hnd : isStrictAsc s.words = true) (pass : packedHint Matrix.pairTargets pds s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueF_sound hv hnd pass
  · split at pass
    · exact Matrix.binateCliqueF_sound hv hnd pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have hp2 : Nat.shiftLeft 1 s.inv = 2^s.inv := by
        change 1 <<< s.inv = 2^s.inv
        simp [Nat.shiftLeft_eq]
      rw [chainBF_eq, hp2] at chain
      rw [successiveDropsF_eq, hp2] at high
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      exact Nat.not_lt.mpr (Nat.le_trans le lo) hi
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => Nat.beq s.bin t.bin && Nat.beq s.inv t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true] at h
    have hb := Nat.eq_of_beq_eq_true h.1.1
    have hu := Nat.eq_of_beq_eq_true h.1.2
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (pt : Nat) (pds : List (Nat × Nat)) (syms : T8) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Option Nat
  | [], s => some s
  | t :: ts, s =>
    match Nat.beq (Nat.land s 1) 0 with
    | true =>
      match packedHint pt pds t (T8.get syms (Nat.land (Nat.shiftRight s 1) 3)) with
      | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 3)
      | false => none
    | false =>
      match Nat.beq (Nat.land s 2) 0 with
      | true =>
        match packedHint pt pds t (T8.get syms (Nat.add 4 (Nat.land (Nat.shiftRight s 2) 15))) with
        | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 6)
        | false => none
      | false =>
        match Nat.beq (Nat.land s 4) 0 with
        | true =>
          match packedHint pt pds t (T8.get syms (Nat.add 20 (Nat.land (Nat.shiftRight s 3) 63))) with
          | true => edgesAux pt pds syms next split ebits emask ts (Nat.shiftRight s 9)
          | false => none
        | false =>
          let r := Nat.shiftRight s 3
          let code := Nat.land r emask
          let tail := Nat.shiftRight r ebits
          match Nat.blt code split with
          | true =>
            match eqOptState (next code) t with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
          | false =>
            match packedHint pt pds t (T8.get syms (Nat.add 84 (Nat.sub code split))) with
            | true => edgesAux pt pds syms next split ebits emask ts tail
            | false => none
theorem edgesAux_sound {pds syms next split ebits emask ts s rest}
    (hv : Matrix.DifValid pds) (hord : ∀ t ∈ ts, isStrictAsc t.words = true)
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask ts s = some rest) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    have ht_ord : isStrictAsc t.words = true := hord t (List.mem_cons_self ..)
    have hts_ord : ∀ z ∈ ts, isStrictAsc z.words = true := fun z hz => hord z (List.mem_cons_of_mem _ hz)
    simp only [edgesAux] at ok
    split at ok
    · split at ok
      · rename_i hcut
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound hv ht_ord hcut
        | inr tail => exact ih hts_ord ok _ tail
      · cases ok
    · split at ok
      · split at ok
        · rename_i hcut
          intro z hz
          cases List.mem_cons.mp hz with
          | inl h => subst h; exact packedHint_sound hv ht_ord hcut
          | inr tail => exact ih hts_ord ok _ tail
        · cases ok
      · split at ok
        · split at ok
          · rename_i hcut
            intro z hz
            cases List.mem_cons.mp hz with
            | inl h => subst h; exact packedHint_sound hv ht_ord hcut
            | inr tail => exact ih hts_ord ok _ tail
          · cases ok
        · split at ok
          · split at ok
            · rename_i hfound
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact later _ _ (eqOptState_eq hfound)
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
          · split at ok
            · rename_i hcut
              intro z hz
              cases List.mem_cons.mp hz with
              | inl h => subst h; exact packedHint_sound hv ht_ord hcut
              | inr tail => exact ih hts_ord ok _ tail
            · cases ok
theorem rowOK_sound {pds syms next split ebits emask s code rest} (hv : Matrix.DifValid pds) (hnd_s : isStrictAsc s.words = true) (past : ∀ i t, next i = some t → ¬Possible full target t) (hnd : doneAt target s = false) (ok : edgesAux Matrix.pairTargets pds syms next split ebits emask (Fused.childrenF s) code = some rest) : ¬Possible full target s := by
  intro run
  rcases Fused.completeF run with terminal | ⟨t,mem,r⟩
  · rw [terminal] at hnd; cases hnd
  · exact edgesAux_sound hv (Fused.childrenF_strictAsc hnd_s) past ok t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : T8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => match Nat.beq v 0 with | true => [] | false => T8.get dictionary (Nat.sub (Nat.land v 511) 1) :: extras dictionary k (Nat.shiftRight v 9)
def insertAll : List Nat → List Nat → List Nat
  | [], acc => acc
  | w :: ws, acc => insertWordF w (insertAll ws acc)
def decodeState (dict : T8) (total code : Nat) : State :=
  let u := Nat.land code 7
  let xs := maskWords roots (Nat.land (Nat.shiftRight code 3) 63) ++ extras dict 5 (Nat.shiftRight code 9)
  ⟨insertAll xs [],Nat.sub total u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem A {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix MorningSuffix
def fieldsAt (pages : T8) (width i : Nat) :=
  let word := T8.get pages (Nat.shiftRight i 4)
  Nat.land (Nat.shiftRight word (Nat.mul width (Nat.land i 15))) (Nat.sub (Nat.shiftLeft 1 width) 1)
def pageBank (dict : T8) (total n width : Nat) (pages : T8) (i : Nat) : Option State :=
  match Nat.blt i n with | true => some (decodeState dict total (fieldsAt pages width i)) | false => none
def chunkAux (pt : Nat) (syms : T8) (bank next : Nat → Option State) (split ebits emask : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      match doneAt target s with
      | true => false
      | false =>
        match isStrictAsc s.words with
        | false => false
        | true =>
          match edgesAux pt (Matrix.difTable s.words) syms next split ebits emask (Fused.childrenF s) code with
          | none => false
          | some rest => chunkAux pt syms bank next split ebits emask (start+1) len rest
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) (start len code : Nat) : Bool :=
  chunkAux Matrix.pairTargets book.symbols bank next split ebits (Nat.sub (Nat.shiftLeft 1 ebits) 1) start len code
theorem chunkAuxSafe {syms bank next split ebits emask len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunkAux Matrix.pairTargets syms bank next split ebits emask start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    simp only [chunkAux] at pass
    cases e : bank start with
    | none => simp [e] at pass
    | some t =>
      rw [e] at pass
      dsimp only at pass
      cases hnd : doneAt target t with
      | true => simp [hnd] at pass
      | false =>
        rw [hnd] at pass
        dsimp only at pass
        cases hord : isStrictAsc t.words with
        | false => simp [hord] at pass
        | true =>
          rw [hord] at pass
          dsimp only at pass
          cases he : edgesAux Matrix.pairTargets (Matrix.difTable t.words) syms next split ebits emask (Fused.childrenF t) code with
          | none => simp [he] at pass
          | some rest =>
            rw [he] at pass
            dsimp only at pass
            intro i lo hi z get
            by_cases eq : i=start
            · subst i
              rw [e] at get
              exact Option.some.inj get ▸ rowOK_sound (Matrix.difTable_valid t.words) hord later hnd he
            · exact ih pass _ (by omega) (by omega) _ get
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len :=
  chunkAuxSafe later pass
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  cases h : Nat.blt i n with
  | true =>
    have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  | false => simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def B : Codebook := ⟨[], (N (N (N (L 0x43) (L 0x151) (L 0x28b) (L 0x1b4ca20) (L 0x2d3) Z Z Z) (N (L 0x303) (L 0xf35544) (L 0x2d35540) (L 0x167) (L 0x1b64a20) Z Z Z) (N (L 0x283) (L 0x365d544) (L 0x221) (L 0x2c31544) Z Z Z Z) (N (L 0x1e72ca0) (L 0x307) (L 0xa5) (L 0x161) Z Z Z Z) (N (L 0xa3) (L 0x253) (L 0x1d60a48) (L 0x1a4829c) Z Z Z Z) (N (L 0x383) (L 0x1a4b2c0) (L 0x3d7da48) (L 0x129) Z Z Z Z) (N (L 0x34c3248) (L 0x603) (L 0x14f) (L 0x1540020) Z Z Z Z) (N (L 0x2c20040) (L 0x3d7db4c) (L 0x121) (L 0x35c6120) Z Z Z Z)) (N (N (L 0x1b) (L 0x2a3) (L 0x423) (L 0x55) (L 0x32b) Z Z Z) (N (L 0xf) (L 0xd3) (L 0x1ab) (L 0x1db) (L 0x1e71d20) Z Z Z) (N (L 0x11b) (L 0x12f) (L 0x31b) (L 0x2ebeb20) Z Z Z Z) (N (L 0x2ebcb24) (L 0x14b) (L 0x111) (L 0x16b) Z Z Z Z) (N (L 0x3bcf2c0) (L 0x1b7ce30) (L 0x1e71d64) (L 0x3b65d30) Z Z Z Z) (N (L 0x1c3) (L 0x113) (L 0x97) (L 0x13b) Z Z Z Z) (N (L 0x1b7cf34) (L 0x3c71544) (L 0x22b) (L 0x1550420) Z Z Z Z) (N (L 0x233) (L 0x149) (L 0x145) (L 0x69) Z Z Z Z)) (N (N (L 0x33) (L 0x123) (L 0x117) (L 0x1a7) (L 0x75d540) Z Z Z) (N (L 0xc3) (L 0x12b) (L 0x247) (L 0x29b) (L 0x1e7c124) Z Z Z) (N (L 0x2b) (L 0x313) (L 0x6f) (L 0x4d) Z Z Z Z) (N (L 0x163) (L 0x2ca2040) (L 0x119) (L 0x1a1) Z Z Z Z) (N (L 0x3248a20) (L 0x2bcf240) (L 0xeb) (L 0x3bcf220) Z Z Z Z) (N (L 0x47) (L 0xc7) (L 0x11f) (L 0x157) Z Z Z Z) (N (L 0x213) (L 0xaf) (L 0x263) (L 0x1b65d70) Z Z Z Z) (N (L 0x4b) (L 0xdb) (L 0x291) (L 0x7b) Z Z Z Z)) (N (N (L 0x83) (L 0x18b) (L 0x3248220) (L 0x1d1) (L 0x79e0a0) Z Z Z) (N (L 0xb3) (L 0xa7) (L 0x1b3) (L 0x1547248) (L 0x2c20048) Z Z Z) (N (L 0xa20040) (L 0x1d72ca0) (L 0x24b) (L 0x5f) Z Z Z Z) (N (L 0xb) (L 0x40b) (L 0x1b4f244) (L 0x1b7) Z Z Z Z) (N (L 0x21b) (L 0x3249a60) (L 0x3a3) (L 0x1d) Z Z Z Z) (N (L 0x9b) (L 0x193) (L 0x393) (L 0x1c9) Z Z Z Z) (N (L 0x23cf240) (L 0x1f) (L 0x287) (L 0x1d7ca48) Z Z Z Z) (N (L 0x207) (L 0x34c2020) (L 0xf5d540) (L 0xe7) Z Z Z Z)) (N (N (L 0x23) (L 0x30b) (L 0x197) (L 0x333) (L 0xe31da0) Z Z Z) (N (L 0x10f) (L 0x2aa2c30) (L 0x1c7) (L 0x1d30e48) (L 0x2ca3248) Z Z Z) (N (L 0x403) (L 0x293) (L 0x1b4f240) (L 0xb1) Z Z Z Z) (N (L 0x143) (L 0x1a3) (L 0x1d36ca0) (L 0x1e3) Z Z Z Z) (N (L 0x3e7db4c) (L 0x1cb) (L 0x3658a20) (L 0x67) Z Z Z Z) (N (L 0x103) (L 0x2a1) (L 0xf36da4) (L 0x249) Z Z Z Z) (N (L 0x20f) (L 0x127) (L 0x1544124) (L 0x2a65d30) Z Z Z Z) (N (L 0x1544120) (L 0x27) (L 0x3451524) (L 0x16f) Z Z Z Z)) (N (N (L 0x63) (L 0x223) (L 0xa9) (L 0x443) (L 0xe324a0) Z Z Z) (N (L 0x53) (L 0xcf) (L 0xcb) (L 0x1d64a20) Z Z Z Z) (N (L 0x1d65a48) (L 0x32c20a0) (L 0x3de7bcc) (L 0xbb) Z Z Z Z) (N (L 0x153) (L 0x57) (L 0x32c3450) (L 0x25b) Z Z Z Z) (N (L 0x203) (L 0x2ebcb20) (L 0x9f) (L 0x6b) Z Z Z Z) (N (L 0x17) (L 0x2ebeba4) (L 0xf7db4c) (L 0x541) Z Z Z Z) (N (L 0x7) (L 0x3b) (L 0x1b45550) (L 0x2aa20c0) Z Z Z Z) (N (L 0x1d3) (L 0xd7) (L 0x95) (L 0x1cf) Z Z Z Z)) (N (N (L 0x183) (L 0x1e71d24) (L 0x15b) (L 0x1e5b440) (L 0xf35d20) Z Z Z) (N (L 0x13) (L 0x8b) (L 0xd1) (L 0x1d72c20) Z Z Z Z) (N (L 0x2bbce30) (L 0x4f) (L 0x2c3) (L 0x109) Z Z Z Z) (N (L 0x1e51544) (L 0x87) (L 0x3e7cb24) (L 0x353) Z Z Z Z) (N (L 0x2f) (L 0x147) (L 0x251) (L 0xc9) Z Z Z Z) (N (L 0x20b) (L 0x8f) (L 0x2ebcb4c) (L 0xa20044) Z Z Z Z) (N (L 0xfbeaa0) (L 0x343) (L 0x1e5869c) (L 0x2ebeb24) Z Z Z Z) (N (L 0x93) (L 0x3bce39c) (L 0x115) (L 0x227) Z Z Z Z)) (N (N (L 0x3bcf248) (L 0x2c20a48) (L 0x413) (L 0x3effbcc) (L 0xf5d544) Z Z Z) (N (L 0x3440020) (L 0x19b) (L 0x217) (L 0x1e7cf34) Z Z Z Z) (N (L 0x5b) (L 0x503) (L 0x323) (L 0x125) Z Z Z Z) (N (L 0xab) (L 0x483) (L 0xe3) (L 0x421) Z Z Z Z) (N (L 0x243) (L 0x107) (L 0x1a60a20) (L 0xef) Z Z Z Z) (N (L 0x133) (L 0x10b) (L 0x73) (L 0x1532ca0) Z Z Z Z) (N (L 0x187) (L 0xf7db64) (L 0x3240020) (L 0x3245550) Z Z Z Z) (N (L 0x18f) (L 0x37) (L 0x38b) (L 0x2b3) Z Z Z Z)))⟩
def E : T8 := (N (N (N (L 0x8888888888888888) (L 0xcccccccccc00cc00) (L 0xffffffffa0a0a0a0) (L 0xffffffffffaaff00) (L 0xccffccccccffcccc) (L 0xff00ff00aa00aa) (L 0xc8c8c8c8c8c88888) (L 0xfff0fff0fff00000)) (N (L 0x5555555555555555) (L 0xf000f000f000f000) (L 0x88888888ddddffff) (L 0x33330000ffff0000) (L 0xeeeeeeeeaaaaaaaa) (L 0x5050f0f5555ffff) (L 0xccddccddccddccdd) (L 0xffff8888aaaa8888)) (N (L 0xcc00cc00cc00cc00) (L 0x55555555) (L 0xfff0fff0fff0fff0) (L 0x77777777ffffffff) (L 0xf5f50000f5f50000) (L 0x1155ffff1155ffff) (L 0xeaeac0c0eaeac0c0) (L 0xffffffccffffffcc)) (N (L 0xffffccccffffcccc) (L 0xffff00ffffff00ff) (L 0xff00ff00ff0000) (L 0xff00ff00ffffffff) (L 0xff880000ff880000) (L 0x3737373737373f3f) (L 0xf0f0f0f0e0e00000) (L 0xfffffffff0000000)) (N (L 0xcccccccccccc0000) (L 0xaaaa8888aaaa0000) (L 0x55ff000055ff0000) (L 0xffffffffeeeecccc) (L 0xffffffff22222222) (L 0x5555555544444444) (L 0xf0fff0fff0ff0000) Z) (N (L 0xcccc0000cccc0000) (L 0x33333333337733ff) (L 0xc0ccc0ccc0ccc0cc) (L 0x55ffff0055ffff) (L 0xf000f000f00ff) (L 0x5555ffff0000aaaa) (L 0xf7f7f7f777777777) Z) (N (L 0xaaaaa0a0aaaa0000) (L 0x7777777722220000) (L 0xddddddddcccccccc) (L 0x444444444444cccc) (L 0x55000000550000) (L 0x7777000022220000) (L 0xff005500ff005500) Z) (N (L 0x5555ffff00000000) (L 0x7777777722222222) (L 0xff00cc00ff00cc00) (L 0x7777777733333333) (L 0x77ffff0077ffff) (L 0xaaaaa0aaaaaa0000) (L 0xffaaaaaaff000000) Z)) (N (N (L 0xffffffffaaaa0000) (L 0xeeeeeeeeeeeeeeee) (L 0xffffffffcc00cc00) (L 0xffffffffffffcccc) (L 0xe0e0c0c0e0e0c0c0) (L 0xff0fff00ffffff) (L 0xc8c8c8c8c8c8c0c0) (L 0xfff0fff0fff0ff00)) (N (L 0xf0f0f0f0a0a00000) (L 0xff88ff88ff88ff88) (L 0xaa00aa00aa00aa00) (L 0x3333330033333300) (L 0xeeeeeeeecccccccc) (L 0x50555550f0fffff) (L 0xcceecceecceeccee) (L 0xffffcc00cc00cc00)) (N (L 0xffffffff) (L 0xff0000ffff0000) (L 0xffff0000ff000000) (L 0xa0aaa0aaa0aaa0aa) (L 0xf5f55555f5f55555) (L 0x11ff33ff11ff33ff) (L 0xecec0000ecec0000) (L 0xffffffff00ff0000)) (N (L 0x33ff33ff33ff33ff) (L 0xcc88cc88cc88cc88) (L 0x505050505050505) (L 0xff888888ff888888) (L 0xffa0ffa0ffa0ffa0) (L 0x3737373737377777) (L 0xf0f0f0f0e0e0e0e0) (L 0xfffffffff000f000)) (N (L 0xaaaa8888aaaa8888) (L 0xaaaaaaaaa0a00000) (L 0x55ff55ff00000000) (L 0xff00ff) (L 0xffffffffc0c0c0c0) (L 0x5555555555005500) (L 0xf0fff0fff0ff00ff) Z) (N (L 0xffaaffaaffaaffaa) (L 0x44444444cccccccc) (L 0xc4c4c4c4c4c4c4c4) (L 0x77777700777777) (L 0xf000f000fffff) (L 0x5555ffff0000ffff) (L 0xf8f8f8f888888888) Z) (N (L 0xff00ff00000000) (L 0xf0ff0000f0ff0000) (L 0xecececececececec) (L 0x5555444455554444) (L 0x55005500000000) (L 0x7777222277772222) (L 0xff00f000ff000000) Z) (N (L 0xa0a0a0a0a0a00000) (L 0x7777777777770000) (L 0xff55ff5500000000) (L 0x8080808080808080) (L 0xaa00aa00aa0000) (L 0xaaaaaaaaa0aa0000) (L 0xffaaffaa00000000) Z)) (N (N (L 0xffffff00ffffff00) (L 0xffccffccffccffcc) (L 0xffff5555ffff) (L 0x77007700770077) (L 0xececccccececcccc) (L 0xff77ff00ff77ff) (L 0xcc00ccffcc00ccff) (L 0xffff000088880000)) (N (L 0x7777777777777777) (L 0xffff0000) (L 0xaaaaffffaaaaffff) (L 0x3333333333330000) (L 0xeeeeeeeeeeeecccc) (L 0x505ffff0505ffff) (L 0xccffccccffffcccc) (L 0xffffcccc00000000)) (N (L 0xffff0000ffff) (L 0x3333333333ff33ff) (L 0xffffffff55555555) (L 0xaaaa0000ffff0000) (L 0xf5f5f5f5f5f55555) (L 0x15153f3f15153f3f) (L 0xecececececec0000) (L 0xffffffff77770000)) (N (L 0xcccccccc88880000) (L 0xcccccccccc88cc00) (L 0x333f333f333f333f) (L 0xffaaaaaaffaaaaaa) (L 0xffaaff00aaaa0000) (L 0x4444444400000000) (L 0xf0f0f0f0f0000000) (L 0xfffffffff0ff0000)) (N (L 0xff00ff0000000000) (L 0xff00ff00ff000000) (L 0x8888888800000000) (L 0xffffff) (L 0xffffffffeeaa0000) (L 0x5555555555ffffff) (L 0xf4f4f4f4f4f40000) Z) (N (L 0x5555ffff) (L 0x7777000077770000) (L 0xc8c8c8c8c8c8c8c8) (L 0xff00ff33ff33ff) (L 0xf000fffffffff) (L 0x5555ffff4444cccc) (L 0xfafa0000fafa0000) Z) (N (L 0xffff000000000000) (L 0xf0fff0ff00000000) (L 0xf0f0f0f0a0a08080) (L 0x5555550055555500) (L 0x550055005500ff) (L 0x77777f7f7777ffff) (L 0xff550000ff550000) Z) (N (L 0xeeeecccceeeecccc) (L 0x777777777777ffff) (L 0xffaa0000ffaa0000) (L 0x8888808088880000) (L 0xcc00cccccccccc) (L 0xaaaaaaaaaa000000) (L 0xffaaffaaffaa0000) Z)) (N (N (L 0xf0f0f0f0f0f00000) (L 0x7777777700000000) (L 0x5500ff005500ff) (L 0xaaaaaa00aaaaaa) (L 0xececececececcccc) (L 0x4040404cccccccc) (L 0xcc44cc44cc44cccc) (L 0xffff0000aa000000)) (N (L 0xff000000ff0000) (L 0x2222222222222222) (L 0xd5d5d5d5d5d5d5d5) (L 0x3333333333ffffff) (L 0xf0f0f000f0f0f000) (L 0x707070777777777) (L 0xccffccffcccccccc) (L 0xffffcccceeeecccc)) (N (L 0xa0a0a0a0a0a0a0a0) (L 0xcccccc00cccccc00) (L 0xffffffffaaaa8888) (L 0xcc00ff00cc00ff00) (L 0xfafaf0f0aaaa0000) (L 0x22ee22ee22ee22ee) (L 0xee00cc00ee00cc00) (L 0xffffffff80808080)) (N (L 0xffffff00ffffff) (L 0xeeee0000eeee0000) (L 0x33ff33ff00000000) (L 0xfff0ff00fff0ff00) (L 0xffccffcccccccccc) (L 0x44cc44cc44cc44cc) (L 0xf0f0f0f0f0a00000) (L 0xffffffffffaa0000)) (N (L 0xf0f00000f0f00000) (L 0xffffaaaaffff0000) (L 0x8888888888888800) (L 0x33333333) (L 0xffffffffffff5555) (L 0x55555555cccccccc) (L 0xf4f4f4f4f4f44444) Z) (N (L 0xcccccccc00000000) (L 0xbbbbbbbbffffffff) (L 0xcc44cc44cc44cc44) (L 0xff33ff00ff33ff) (L 0xf00ff000f00ff) (L 0x5555ffff5500ff00) (L 0xfafaaaaaf0f00000) Z) (N (L 0xffffff00ffff0000) (L 0xf5f5f5f500000000) (L 0xf0f0f0f0c0c0c0c0) (L 0x555555555f5fffff) (L 0x5500550055ffff) (L 0xa0aaa0aaa0aa0000) (L 0xff555555ff000000) Z) (N (L 0x55005500550055) (L 0xccffccffccffccff) (L 0xffff5555ffff5555) (L 0xaaaaaaaa22222222) (L 0xee00ee00ee00ee) (L 0xc000c000c000c000) (L 0xffaaffaaffaaff00) Z)) (N (N (L 0xaaaa0000aaaa0000) (L 0x33333333ffffffff) (L 0xf0f0f0f0f0fffff) (L 0xcccccc00cccccc) (L 0xeeaa0000eeaa0000) (L 0x505050505050f0f) (L 0xcc88cc88cc88cc00) (L 0xffff3300ffff3300)) (N (L 0x3333333333333333) (L 0x3333333377777777) (L 0xf4f4f4f4f4f4f4f4) (L 0x55550000ffff0000) (L 0xf0f0f0f0f0a0f000) (L 0x1111111155555555) (L 0xd5d5d5d5d5d55555) (L 0xffffccccff00cc00)) (N (L 0x5555ffff5555ffff) (L 0xcc00cc00cc00cc) (L 0xaaaaaaaa) (L 0xcc888888cc888888) (L 0xff008800ff008800) (L 0x3333777777777777) (L 0xeeeeeeeeeeee0000) (L 0xffffffff88880000)) (N (L 0xffff0000aaaa0000) (L 0xf0fff0f0a0ff0000) (L 0x3737373737373737) (L 0xfffffff0ffffff00) (L 0xffff0000a0a00000) (L 0x5500550055005500) (L 0xf0f0f0f0f0f0f000) (L 0xffffffffffaaffaa)) (N (L 0x333333337777ffff) (L 0xffffcc00ffffcc00) (L 0xaaaa00aaaaaa00aa) (L 0x88888888) (L 0xffffffffffff8888) (L 0x55555555dddddddd) (L 0xf4f4f4f4f4f4fcfc) Z) (N (L 0xffffffff88888888) (L 0xc0c0c0c080800000) (L 0xccc0ccc0ccc0ccc0) (L 0x1111333311113333) (L 0xf0f0f00ffffff) (L 0x55ff55ff55ffffff) (L 0xfafafafa00000000) Z) (N (L 0x8888888888880000) (L 0xffffaaaaffffaaaa) (L 0xf0f0f0f0f0f0c0c0) (L 0x5555555577777777) (L 0x550055ffffffff) (L 0xa0aaa0aaa0aa00aa) (L 0xff55ff00ff00ff00) Z) (N (L 0xfcfcfcfcececcccc) (L 0xff55ff55ff55ff55) (L 0xffffff0000000000) (L 0xbbbbbbbb33333333) (L 0xff000000000000) (L 0xc0ccc0ccc0cc00cc) (L 0xffccccccff000000) Z)) (N (N (L 0xff00ff00ff00ff) (L 0xcccccccc88888888) (L 0xf0f0f0f5f5fffff) (L 0xff00f000ff0000) (L 0xeeaaeeaaeeaaeeaa) (L 0x505050505055555) (L 0xccc0ccc0ccc0cc00) (L 0xffff5555ffff0000)) (N (L 0xffffffffaaaaaaaa) (L 0x33ff000033ff0000) (L 0xf5f5f5f5f5f5f5f5) (L 0x5555ff005555ff00) (L 0xf0f0f0f0f0f05050) (L 0x111133335555ffff) (L 0xdd55cc00dd55cc00) (L 0xfffff0ffffff0000)) (N (L 0xc0c0c0c0c0c0c0c0) (L 0x4444444444444444) (L 0xcccccccc) (L 0xeeaacc00eeaacc00) (L 0xff00ff00cc00cc00) (L 0x333f333f333f33ff) (L 0xf0000000f0000000) (L 0xffffffffcc88cc88)) (N (L 0xffffffffcccccccc) (L 0xfffffffff0f00000) (L 0x5555555555550000) (L 0xffffffff77777777) (L 0xffff7700ffff7700) (L 0x5500ff005500ff00) (L 0xf0fff0f000ff0000) (L 0xffffffffffffff00)) (N (L 0xffffffffff00ff00) (L 0xfffff000fffff000) (L 0xaaaaaa00aaaa0000) (L 0xff00ff00) (L 0x77777777) (L 0x555555ff555555ff) (L 0xf5f5f5f555555555) Z) (N (L 0xffffffffff000000) (L 0xaa00aa00aa00aa) (L 0xcccccccccc000000) (L 0x115533ff115533ff) (L 0xfffff000fffff) (L 0x55ffffff55ffffff) (L 0xfafafafafafa0000) Z) (N (L 0xdddddddddddddddd) (L 0xffffccccffff0000) (L 0xf0fff0fff0fff0ff) (L 0x55555f5f00000000) (L 0x5500ff5555ffff) (L 0xaa000000aa000000) (L 0xff55ff55ff00ff00) Z) (N (L 0xff00ffffff00ffff) (L 0xfff0fff0ffa0ff00) (L 0xffffff00ff00ff00) (L 0xcccccccc80800000) (L 0xff0000ffffff00) (L 0xc0ffc0ffc0ffc0ff) (L 0xfff00000fff00000) Z)) (N (N (L 0xaaaaaaaaaaaa0000) (L 0xff000000ff) (L 0x3333000033330000) (L 0xff00ff55ffffff) (L 0xeeee0000aaaa0000) (L 0x50505050505ffff) (L 0xcccc888888888888) (L 0xffff7777ffff0000)) (N (L 0x5555555500000000) (L 0xa0a00000a0a00000) (L 0xfcfcfcfcfcfccccc) (L 0x7700770077007700) (L 0xf0f0f0f0f0f08080) (L 0x1111ffff5555ffff) (L 0xddddccccddddcccc) (L 0xfffff5f5ffff0000)) (N (L 0xaaaaaaaa00000000) (L 0x88888888cccccccc) (L 0xf000f000f000f) (L 0xf0f0f0f0e0e0c0c0) (L 0xff555555ff555555) (L 0x3377000033770000) (L 0xf000f000f0000000) (L 0xffffffffeeee0000)) (N (L 0xf0f0f0f000000000) (L 0xff000000ff00) (L 0x55555f5f5555ffff) (L 0xffffffffaa000000) (L 0xffffccccaaaa8888) (L 0x5555000000000000) (L 0xf0fff0f0f0ff0000) Z) (N (L 0xf0f0f0f0a0a0a0a0) (L 0xffffffff0000ffff) (L 0xaaaaaa00aaaaaa00) (L 0x333300003333) (L 0xaaaa00000000) (L 0x555555ff5555ffff) (L 0xf5f5f5f5f5f50000) Z) (N (L 0x55555555ffffffff) (L 0x3333333322220000) (L 0xccccccccddddffff) (L 0x333333337f7fffff) (L 0x33333300ffffff) (L 0x7700000077000000) (L 0xfafafafafafaaaaa) Z) (N (L 0xff00ffffffffff) (L 0xff00ff00ffffff) (L 0xfafafafafafafafa) (L 0x5555777700000000) (L 0x55555500ffffff) (L 0xaa00aa00aa000000) (L 0xff55ff55ff550000) Z) (N (L 0xffaaff00ffaaff00) (L 0xffff8888ffff8888) (L 0xffffffff00ff00ff) (L 0xccccccccccccffff) (L 0xff00aa00ff00aa) (L 0xc4c4c4c4c4c44444) (L 0xfff0f0f0ff000000) Z)) (N (N (L 0xffffffffffff0000) (L 0xaaaaaaaaffffffff) (L 0x55ff55ff55ff55ff) (L 0xffffff00000000) (L 0xeeeeccccaaaa0000) (L 0x5050505ffffffff) (L 0xccccccffccccccff) (L 0xffff888888888888)) (N (L 0xff000000ff000000) (L 0xfcfcfcfccccccccc) (L 0xffccccccffcccccc) (L 0x7777707077770000) (L 0xf0ff00fff0ff00ff) (L 0x1155115511551155) (L 0xddddffffcccccccc) (L 0xfffffcfcffffcccc)) (N (L 0xfffff0f0ffff0000) (L 0xc0c0c0c0c0c00000) (L 0xff00ff00aa0000) (L 0xff00ff00aa000000) (L 0xff55ff00ff55ff00) (L 0x33773377337733ff) (L 0xf0f0f0c0f0f0f0c0) (L 0xffffffffeeeeeeee)) (N (L 0xf0f0f0f0f0f0f0f) (L 0x3300330033003300) (L 0x5555777755557777) (L 0xffffffffaa00aa00) (L 0xfffff0f0aaaa0000) (L 0x55554444ffffcccc) (L 0xf0fff0ff00ff00ff) Z) (N (L 0x555555555555ffff) (L 0xffff) (L 0xaaaaaaaa88888888) (L 0x55555500555555) (L 0xc000ccccccccc) (L 0x55557777ffffffff) (L 0xf5f5f5f5f5f5ffff) Z) (N (L 0x5555000055550000) (L 0x3377337733773377) (L 0xccccffffccccffff) (L 0x3377777733777777) (L 0x440044cccccccc) (L 0x7744774477447744) (L 0xfafafafafafaf0f0) Z) (N (L 0x33ff330033ff3300) (L 0x4444cccc4444cccc) (L 0xfcfcccccfcfccccc) (L 0x555577775555ffff) (L 0x5f005f005f005f) (L 0xaaaa888800000000) (L 0xff55ff55ff55ffff) Z) (N (L 0xffffffffa0a00000) (L 0xffffaaaaaaaaaaaa) (L 0xffffffff33333333) (L 0xccccffccccccffcc) (L 0xff00cc00ff00cc) (L 0xc4c4c4c4c4c4cccc) (L 0xfff0fff000000000) Z)))
def p10u3d0 := pageBank E 13 1 9 (L 0x1fb)
def p10u3d1 := pageBank E 12 24 15 (N (L 0x67f62fed1fdd5fb07f697e927d27fa4ef437e86dd41da37f46fa89fd13f2) (L 0x23f71fee6fdbdfb5ff677ed0fd87fb) Z Z Z Z Z Z)
def p10u3d2 := pageBank E 11 194 26 (N (N (L 0x909fe4240df90906fe42013f22304fc89813f21e04fc8241ff29304fc84013f20304fc86413f209187c84413f23604fc80013f9) (L 0x3093e86424fa05093e84896fa11093e8a824fa12733eb6424fa01093e8492cfa124abe92024fa0809de88c27fa1709fe83827fa) Z Z Z Z Z Z) (N (L 0xd267a82013fa1e04fe85c13f20e04fc8001ffa0049fe84013fa0304fe86413fa0504fc80061fa2a04fc80413f2001b7e82425f9) (L 0x26093e87824fa17093e83824fa10097e80c25fa19097e81425fa0025fe801cdfa006cfe80425fa004b7e8012bfa00247e84024fa) Z Z Z Z Z Z) (N (L 0x106fa80099fa0d097e4340df90806fa88c1bea2606fa85c1bea0e06fab001bea1006fa80c1bea0506fa8350fea2a06fa834c1ea) (L 0x13ec0c0b7b001dfec002bfa0308eec0035fa001e7e82003fb0e00fcc005bfb1000fec0c03fb0500fcc0017fa08093e88c24fa) Z Z Z Z Z Z) (N (L 0x2a107680441da0806fe8981bfa1e06fa85c1bfa0e06fe80181fa1006fe80c1bfa1906fa8141bfa0043fe8441bea2a06fe800c1fa) (L 0x3fcc00d1fa001bfe801c5fa00727e8005ffa000efec201cfb0028fe8005dfb000e7e820077b0023fe801cffa1702fcc0005fb) Z Z Z Z Z Z) (N (L 0x6066e9640dba01036e9f00dba00037e42041da23107689841da1e107685c41da0e107684041da03107686441da05107684441da) (L 0x276c000ffb) Z Z Z Z Z Z) (L 0x67e800b3fa11036e8a80dba01037e800f9fa06097e41827f908036e8780dba17036e8380dba06196eafc0dba19036e8140dba) (L 0x6709de844277a2a09de84cbf7a3e09de804277ab009dea2c277a08037e88c0dba26036e80065fa005ffe8400dba03036e8140dfa) (L 0x33fe840277a0309de864277a0509de84427fa002ffe8007dfa0109fe80161fa0045fe88c277a2609de878277a1709de838277a))
def p10u3d3 := pageBank E 10 328 35 (N (N (L 0x2ff2000404f4820120f79000b813f20801826e4061104ec8206c09f9080d813f2031b027e4000804fe4003c09fc800001ff90008027f2000304fe4003209fc8000061f9) (L 0x1702883a40002107680004206d01814415a001d883b4061110668200220ed0700441d20016883b42001107680c0220ed0280441d20002037b4000706fe8000e0df90000197fa) (L 0x1702849e40002093e8002a12fc8000c977a0800849f41c01093c8005a127d0280425f2000092ff4000b097e4000295f900001cbfa0004121f4000069fe8009005f900000affa) Z Z Z Z Z) (N (L 0x497ff2003e04fe4016009fc800002bf90004833f2005904fe4006c06fc8000079f90804837f2000f06fe4018009fc880241bf90304837f20a0906fc400600dfc800250ff9) (L 0x1681b740a01036c8040c0cdd2c8040dba003e033740008037e4000032fc800140df90000033f20001037e4000e20ed0001c41d2000e883b4100e10368005c20ed0400c415a) (L 0x1005e6060500dcc000215f90002017fa000702fe400006f7e800200bfd0000c17fa000282fe4000409368000e127d0001c24f2000e849f4002e093e8003812fc8400c247a) Z Z Z Z Z) (N (L 0x302826e4003b04fc8200209f9000b413f20049807e4200104fc80c0209f90000461f200040dbf400101b7e8000636fd0002497f90004a5bf2000017fe4001e13fc8019c13f9) (L 0x5801bf200000e7e4000806cd0001c0dba000381b64001d036e8201c065d0b8140db2000101b740002032e8007606dd04018193a050303274003e036e4200206dd070040db2) (L 0x100cf6000523de80000edfd0005c2bf20001856f4001123ee800061add0001003db00009a3f4001d00fcc201c017980004a3f2000049bf400010e7e8000247fd0000803f3) Z Z Z Z Z) (N (L 0x90837d4200d267a80c1a4cf50001013da0003827e40009347e40012e4fc8007413f20807025e4000807be800121cfc800248ff90004b9ff2000204fc800040979000141ff2) (L 0x100081b740601036e8140206f90000419fa002c807f4000b037e400207cdd0181825b9000604bf2000625fe4000c96fc800006ff9003381bf20a0609de4440c13dc8081827f9) (L 0x71a1f4000828be80000e3fd0000c095b000181ee60003345e8001047bd0000311fa00028bfe400000576c00002bfd0000814db000106df6000203bcc00042b7d0000056fa) Z Z Z Z Z) (N (L 0x3837d4000706f88001acbf5003f41bea000e837d4100e06ba801f80df5000b81bea0801836d4000d657a85c0a0df1000081bea0001035d4060506da8401a60d50403499ea) (L 0x670084ef402132fde8f80213bd00350273a8b0084ee4000403768000e06f900018d1f9001701b741003034e80004067d018140d3a000a81bf20008065e8000a0cbd0016423ba) (L 0x217b40000147e8000e28f90000051f200003fff40000357e8000083fd0003808db) Z Z Z Z Z) (N (L 0x50684bf20087097e4001a4bfc803641bf90024037f2100d037e4018006fc8003465f9030681b720a0d037e4010e06fc8003419f9003001b72004c037e400001afc800101bca) (L 0x80084ef41c0109fc800ce01fd08004277a030084ef40a0109dc800025ffd000f803fa000584ff200006a6e8011601f90884cbf3a008004ef400671f5e8380213b9000b4277a) Z Z Z Z Z Z) (N (L 0xa837f2061106ea8001a3cfc80040c1ba0800837d41c0106f88005a0df5080041bea0300837d40a0106f8800104cfd0000243fa0008133f40003267e8401a12fc8183425f9) (L 0x1b84ff2002f09fe4003a13bd04038267a001704ef4006701de85c0a13b900008277a000104cf4003b09de80c22139d0006827f9000897f740000807e800103ebd000f80b7a) Z Z Z Z Z Z) (N (L 0x6b8bf200007efe8005e0dfc800741bfa0807035f4000d28fe40000fcfd000b81bfa0006873f2100306de80000cafd0b8141bf20001037f4000206be80c0a0dbd000ec1bea) (L 0x302848f4003b093e80c244b3d0184424ba1000849f40601093e8140212790084896fa0109255e4001272be801a6127d2401424f2002b849f4000409d68000e13bd0001c2772) Z Z Z Z Z Z))
def p10u3d4 := pageBank E 9 220 40 (N (N (L 0x38241bf100002597f900403c1af9000001f3f900283c1bf13028241b7100002017f900004017f900000c17f900001417f10020241ed200181013520020d813d200001013d900001c13f10000201ef9) (L 0x1f014037200019c17f900002cbff90000f817f900022c17f10018100d1a00181c0d3200100c0c3a000010195a00001c1972000008187a0010040cf23028040d32002804197200282c0df100002c19f9) Z Z Z Z Z Z) (N (L 0x101eda00001c1ef200002813d200102812d200106c12f20000081ef200100c127200200413d20000106dda0000d839f9000002cbf9000000d5f9000002d5f900035013b90000d819f90020241bd9) (L 0x302804247200295c24f2007010265a000028275a001028265a00106c267a00101c2672000068bfb90000f8095a0000f80f720000087c7a002004275a00e8042772807004267200100427720010042672) Z Z Z Z Z Z) (N (L 0x18019b900013019f900000c35b90070101aca0018101b4a00181c1b620000281bca000034dfea0010281aca00101c1ae2001034deea00100c1a6a00203499ca0003fc13f900000051f900701012d2) (L 0x817f200000816f20018141772001810245a00181c247200002824da00200424da00e80424f200100424f200282c25f100002c97f900001090da0001200ef200000890f2000014aff20003b424f9) Z Z Z Z Z Z) (N (L 0x3028041b6200001099da00013039f900103424f9001834977900034c1bf90240141bf100015c1be90020340dd90038340df18018340d390003280db90010340cf93028340d3900403419790028341979) (L 0x7004d0f2004004a2f200002803d300000457f200102802d300100456f200000456f200100c02730028048f720018042b7200001017da00002cd1f900007417f200403816f200002c39f900002c8ff9) Z Z Z Z Z Z) (N (L 0xdffa00003457f90010281ada00106c1aea00101c1af2000008defa00103456f900003456f900100c1a7a00018039b90020041bca00e8041be28070041ae2000834a3e10010041be20010041ae2) (L 0x84afa00000850f200002856da00006c56fa00001c56f20000095efa0002bc56fa00012056f200000c567a0000088e7a00000307ba00000071ba0000688fb90000050bda00000507f200701002d3) Z Z Z Z Z Z) (N (L 0x100c405a00e80441d280700440d200100441d200100440d230280441520000a01bf90038a01bf100003507f90070101ada004034a2f9000035c7f90018101b5a00181c1b720028bc1bf10000281bda) (L 0xa01ef200001c51f10000390ada000010a2da00000d0b5a00000c51720000108f5a00001c8f720000010dda0000015ffa0000090cda00002836db) Z Z Z Z Z Z) (L 0xe8040db28070040cb20010040db20010040cb2500818193201f0040db90000100dd900001c0df10000080cf9000020197900001419790028040df100000419f900181c415200106c40da00101c40d2) (L 0x16417f900181897390000309779500818277100000439f900001907b90070100c9a0000280d9a0010280c9a00106c0cba00101c0cb2002018191a0038181932001018183a01f0140d390020040d9a))
def p10u3d5 := pageBank E 8 79 42 (N (L 0xc080d034643038340d3108060d030e40020341959000e0d065c400103418790000001c6e400506c12d200000a07b4800203c1ad9000e0f06bc4000015f3f100000405f64001814177100000407b6400001c1ef1) (L 0x6f15be40000084af9015e0d15ba400083507e138080106b08800834a2e100140106f0800083457e108140106b0820083456e100020d15b842018041a6200140d093640001bc24f900044806bc400295c1be1) (L 0x380801032480050040d92081401032482008181832f80a01034c40000101959000007065c40000081879000401033c4002804197108060110148002034a2d900141b06b2800503456d900360d15ba400383456f1) (L 0x238bc800100c1672000a0b23dc400500424d200000a24348000008aef200141b09968e02004265200140109d48205004265200043e009c82018040c32000401061c800102c0cf1000a0b065c400506c0c9a) (L 0x6d0cda00000a12b6800015c56f2001c0142b48002004a2d2000001437480010050cd200140115b4800000912f200008915bc80018045672000401239c800701016d200000a05f4800102816d2) Z Z Z)
def p10u3d6 := pageBank E 7 11 40 (L 0x2912d2000028e2d2000028aed200102c187100100418710000284ad9400834a2c1a0083456c10012241ae10051201ad100115c1ae1)
def p10u3d7 := pageBank E 6 2 31 (L 0x29120d60d15c1ac1)
def p11u2d0 := pageBank E 13 1 9 (L 0x1fa)
def p11u2d1 := pageBank E 12 29 17 (N (L 0x19fd02fe9d7f493fa91fd08fe90ff515fa2afd0b7e853f56ffa01fd217e81bf213f9) (L 0x67fa08fd11fe89bf43ffa2cfd0f7e85ff41dfa10fd01fe893f453fa) Z Z Z Z Z Z)
def p11u2d2 := pageBank E 11 330 27 (N (N (L 0x3a827f209187e40030fcaf013f924827f21104fe48609fc8a813f904d77f2003efe42c09fc85013f10023bf20104fe40056fc8d813f9) (L 0x6ebf400eefe83c2afd00177fa150a7f42a02fe8545afd000b5fa150f3f2001e7e41016fd0982dfa0048bf4160bfe81c16fd0402dfa) (L 0x705df433087e81010fd08c21fa17043f400177e8201ffd04059fa0f043f4100bfe81c10fd24021fa00243f4db087e800dbfd04039f9) Z Z Z Z Z) (N (L 0x11827f22604fe43e09fc8b013f90f027f21704fe41c09fc8241ff90003ff29304fe42009fc80c13f912027f22904fe43209fc81413f9) (L 0x8817f47508fe80106fd04435f90006bf20821fe801d1fd10c21ba0c90ff44302fe8108afd001c1fa14a2bf400bb7e80088fc82055fa) (L 0x3205ff400327ea1417fd05c5ff9000bff20e0efe8001dfd0384fda0009fb40e237e80046fd0201dfa04039f40e0fbe83c0efd0382ff2) Z Z Z Z Z) (N (L 0x3033f200067e4b206fc8440df91501bf216037e42806fc8016df90081bf242037e40055fc9f00df9031bbf200377e46609fc82013f9) (L 0x703f42648ee801befd0015bfa0025ff23308fe81011fd0b023fa0020bf41008fe80611fd00c23ba12047f41908fe8ca11fd000cbfa) (L 0x1307df4000c7e80018bd000a1fa001dbf40084fe80045fc8022dfa002d3f41e547e800a8fd7603dfa1307bf41e163e81017fd0782ffa) Z Z Z Z Z) (N (L 0x1301bf21f037e45806fc8780df90b81bf20e037e40c32fc80065f95f81bf210037e40606fc8900df91481bf219037e40a06fc9d40df9) (L 0x1817f40302de85205fd0640bfa1f817f4001ffe87605fd00077fa02857f2000afe41049fd003b5fa0065bf400337e89205fd02123fa) (L 0x401fe40003fe80007f902066fa0408ff43411fe80034fd0d0477a000d2f4008e7e84637fc8006ff90024bf42620fe80041fd0204dfa) Z Z Z Z Z) (N (L 0x15007f44a00fe82801f9001f5fa0082ff20005fe41042fd07885fa0810bf403217e8005cfd06485fa21047f433037e41006fc88c0df9) (L 0xc8a7d43302fe81005fd08c0bfa13017f41f02fe85805fd0780bfa0b817f41702fc81c05fd0080bfa0000bf40202be800027d0400bfa) (L 0xbefd00101fa0418ff40031fe81004ed00009fa00013b40810fe80021fd0200ffa) Z Z Z Z Z) (N (L 0x7007e40151fe800a3fd0b403fa000b7f41000fe80601fd09003fa0c807f40500fe80a01f91d403fa3f807f44900fe82201fd10c03fa) (L 0xcf2ff400617e83233fd02033fa0c88ff4260cfe8321ffd06459fa0f067f4190bfe81c19fd00173fa0c88bf419117c80022fd00045f2) Z Z Z Z Z Z) (N (L 0x46bf400597e810b7fd0035bfa006aff40055fe8009afc8cc03fa04007f42300fe84c01fd07c03fa16007f41e00fe82e01fd03803fa) (L 0x1842f423127e83e24ed000bdfa1205ff40e127e80624bd001b9fa002e3f40814fe84629fd09853fa1485ff40e14fe82029fd00c53fa) Z Z Z Z Z Z) (N (L 0x185bf41602fe8017cfd0a82dfa04053f41f0a7683c14fd05c29f200207f4100a7e80614fd06429fa02853e40027fe82214fd0a829f2) (L 0x73f2035efe801defd00c67fa0400ff40801de80623fd00c3ffa018b3f41e01fe80617fd03807fa00433f4032a7e806a7fd00c21ba) Z Z Z Z Z Z))
def p11u2d3 := pageBank E 10 890 34 (N (N (L 0x60104fe4280413f10001187e40020adf9001e2b7e40002b7f900102b7e4000cadf900192b7e40044adf9000046f6440d813f9003607fe480d813f9063604fe400d861f9) (L 0x8377e40078ddf90029377e4018c13f9100404f64001013f9000404f64408413f9002104fe4401c13f1000704fe4001c13f100084f7e400013df9003404fe400d01379) (L 0x4203fc8010839f90000ebfe8000cb97a00001dfe8010845f200192e5e8190823ba005c08fe8010835f900be036e440100dd90004037e400100dd91021037e400840df9) (L 0x122fe400045ff9001d00fe8403802fa1c1d00fc8007403f21c2700f48009c03d2100e00fc8403802f21c1f00bc80005a3f9000068fe4003803f2102d00be8000387fa) (L 0x110afe400020bfa0000a87e4184435b900650d7e400449df900330d7e4002035f9002c0d7e4000139f900100d7e4000c35f900030d6e4009035f900190d7e4001435f9) (L 0x847e800148bf9000517fe4001c2ff22e0517fc401180bfa000a02f68006c0bfa000702fc8105c0af200000efe80001b1fa000205768000015fa000005768000837fa) (L 0xe0c3e80038307a000016fe8003951f2001e13f6800742ff200270bf480038c8fa001002768004043fa001003fc800406ff90010577e8000337fa002e577e800015dfa) Z) (N (L 0x201404fc4185013f1321404fc4005061f1221404fc400211df900003a7e40000e8f9008e0ff64000223f90000557e4400413f91c0104fc400b413f9000107fe4800413f9) (L 0xa01037c7f8040df90206067e4000419f9b201037e650040db92801037c401700df90042067e4000279f900082afe40064abf900052afe40004abf9007c067e406280df9) (L 0x305fe4009017f9001905fe4001417f9000505fc401d417f9000b35fe40000d7f9004905fe4004417f9004305fe400a817f9000b67fe4005017f100042176800032bfa) (L 0x400fe8001003da100700fc8001c03f200081afe840cc02fa003400fe800d0037a00011bfe4024803fa004100fa8006003fa001800de8014003ea0000d57e8042403f2) (L 0x8413e8020858fa00110e7e4400c233a062c08ee81890233a00dc08ee8004445f2000308ee80020cb7a000208be818440b3a006502de800fc23ba003b08fe80001adfa) (L 0x507e4008c45f20026117c8008af1f20094117c8008941f1000402f6800840bfa003402de8000237fa00051bfe401040bfa001802de801400bfa00008a7e801d80b7a) (L 0xe0276800380ff200080ede800204fda0008237e8000004fa100e02368003808fa000e02368403842fa100e03bc800380efa00080ebe840384eda100e233e800743efa) Z) (N (L 0x5d7e40078fbf90000d9fe401f453f90000567e4405813f9012204fe400581ff9201604fe4185813f90016187e4000119f9101404fc4f85013d13c1404fc400501ff1) (L 0x85b7e40000e7f9000039be40000e5f90000395e4000153f90000697c440040df91c01037c400b40df90001197e480040df90601037e520040df93201037e428040df9) (L 0x7f05fe40004d7f9004a05fe400cc17f9000805fe4008c17f9002605fe4007c17f9002c05fe4007817f9001705fe4003817f9000b227e4000089f900de05fe4004017f9) (L 0x141e7c4000271f90008597e8000325fa0000d77e802dc09da00b703fc8000291f90000a5fe4002157fa00004efe4002135f9008000fc8000391fa006300fe8401003da) (L 0x491dfe801242bf90000e0fe8024409da009103fc8000257f90000977e400215bfa00004dfe400212ff900be08ee8000395fa000408f68008423ea001103fc800448bf9) (L 0x1902768006443ea001903fc800646ff90000e6fe80060337a001922fe400645ff900008ffe800644fda0000767e4006541f93222507c4005c45f2000e117c8000129fa) (L 0x1766fe404285ff90017357e400205ff9001e17fe400bd9bf9000066fe400bcd5f90000357e4000399fa001d13f6800748dfa00272376800389bf9000026fe4000005fa) Z) (N (L 0x5185e4000231f9018f187e4049013f900bc07fe406c413f906bc04de402f06179006604fe4184413b9481104fe4019413f90011187e402ec13f9005a04fe40020fbf9) (L 0x101067e402940df90059065e418440db90011067e440580df91c16037e4005865f92c05037e4005819f90000bf7e440500df90a14037c4013c0df90014067e404680db9) (L 0x101400fc8f85003d2008100fc8805003f2061400fc8013c03f20000ea7e80015f5f2100105fe4700417f100a305fe400b417f90001227e4800417f9060105fe4280417f1) (L 0xb40a76800505ff100008efe8002102fa00140e7e4f81429d200140afc4007c9fda001727fc8000081fa0000203e8000c9f7a000081fe8184429ba22050a7c8005035f9) (L 0x151cfe4000073f900151cbe4000072f900100afe4000c2bf900290afe400642bf90015af7e40054f1f900003c7e4001093da004903fc80003b3fa000224be801980b7a) (L 0x317c8000359fa002417fe4707c48da005e073e8187c495a005e01de8000259f9000e5c7e8001053da002903fc800a46ff9002917fe4009c53da00290e7e400016bda) (L 0x1d00c5e80060637a001818dc80000c3fa000030fc800020ffa0000a6fe4000193f90000367e40001d7f9001e7afe40001ebf9001ecd768007883ea00040bf6801905ff9) Z) (N (L 0x2204fc40065e5f92e0504fc4000813f9000204be400141ff9060504de400ec13f90000187e4002061f9001e187e40002bff90010187e4000c61f90029187e4006461f9) (L 0x33067e4002019f90008065e4008c19f9001f067e400b019f9001e067e4005c19f9000e067e400027bf901d2067e4004019790024065e400a419f90005067e400141979) (L 0xfe0500dc8019803fa920500fc8184403ba220500fc8041803f200010d7e6184003ba860500fc802ec03fa540500fc8000479f9011900fea504003ba940500fc8000587f9) (L 0x100e0b3e800b82dfa00160e7e4400c2d7a010c0b768b05c0bf200020b7e800082cfa061602de8000323fa00160afe4005879f900040a768001c29f200001d7e8014029da) (L 0x20abe4001473f900051cbe418142b79003f0afe400ec2bf900053c7e400cc2bf900080afe4008c2bf900260afe4007c2bf9002c0afe400782bf900170afe400382bf9) (L 0x10035e9e8000c6ff900030c5e8000ced7a000322fe4000e2dba0003325e8000c5ff900030ede8000c4fda100e019e8400ca97a0003b37e400906ff90000027680000c5fa) (L 0x297e400dca5790000295e4000277f9002629fe40000a7f90000177e8009809da002603fc80021257a000820fe8000063fa000018fc80063657a00dd0c5e80060095a) Z) (N (L 0x307fe4195013f906a704fc4000de7f9000079fe4f89013d9005e04fe400901ff9062404de402e013f90000897e400a41ff900c204fe400641ff900b904fe4c88813f1) (L 0x22037c4000281f92e05037c400080df90405033e400080cf90005197e418140d797e05036e400fc0db9003b037e400027ff91006065e402fc19f90a06065e404040df9) (L 0x3c0500fc8101403f2000200fc8101402f2000200bc8001547f25a0500fc8801403f2060500fc8181403727e0500fc828042bf1012500fe871fc03f2011500fe8008803f2) (L 0xeb7e801680bfa0000387e4016879f900081e7e4007879f90000997e400a479f900051e7e4000263f901891e7e400102dda001603fe800580ff2001617fe400742dfa) (L 0x2019e819500b7a000214be8000832fa00021fbe8000c0b7a0005427e4000109f900021dbe80001c3fa003b14fa8000329fa0000817e800ec45f22e050afc400082bf9) (L 0x1c62fe400018bf9001c627e4000189f90000cef68000c09da000310fe8000c0ff2100331ce8400c095a0003025e8000c095a100310de8400c0f72000303de8000c0f72) (L 0x71d7c806c00ff200071afc8042c0ff20007147c400cc08da0008403e8008c09da002303fc800d14d7a00341bfe400d06f790023297e4008ca57900081bfe400dca5f9) Z) (N (L 0x100907be400201ff9000807be4007c1ef9001e07fe4005c1ef901c607fe400036df900b107fe4024c1ef9002e04fe400401ff9009004fe4045c21f900008bfe4400c1379) (L 0x8197e4008c64f9001f193e4007865f9018c197e400b80df90090037e4400c0d790000067e4f8900dd9005e037e402e00df90000887e400a465f90019197e400880df9) (L 0x1c2400fc81890037a00c200fe8706403f200b900fe8701403f2000200fe8000802fa060500de800042bf9660500fc8401403f2460500fc9301403f23e0500fc9601403f2) (L 0xb77e4002111f90000517e400a511f9000050fe40002b9f90000ddfe800a809da002a03fc800026bf90000ee7e80001d3f90002153e800a82bf9002a387e40020b5fa) (L 0x8013e80009b0fa00c1013e8000814fa000205368000836fa00e1013e800080efa000203bc8003804fa0002083e8001439f9000201be8185c0b72000201de8100c0a7a) (L 0x2e0e7e4004191f900900e7e4036c39f9001062fe4004189f900330e7e4002039f900230e7e4007c39f9002c0e7e4007839f900170e7e4003839f9001c647e4000191f9) (L 0x6310fe8001043da000403f6800840ffa0008147e4018c0ff2000403f4800840ff2100203bc8401c6bf21007147c4000217fa0007147e4000051f90007bbfc806f00ff2) Z) (N (L 0x11c04fe4024813f9004104fe40002c5f9001804fe400601379005004fe400034df9007604fe402d013f9001eb0fe4019013f9001d04fe4011813f9000007fe4403812f9) (L 0x1007037c4001c0df90007037c4002133f900004cfe4000065f90018037e400600d790000d07e401d80df900a8037e401900df9001d037e4009c0dd90000a0fe440380cf9) (L 0x816be800b43efa002d163e800b42efa002e00fe8704003f200da00fe80001b5fa20010e7e4000439f9100300de8700c03f2065400fa81a9c03f23e2400f68017803fa) (L 0x750d7e400689df90000277e40068c1b9004302768010c0ff20000cc768010c45f2000221be8010c2bf9000445768001d15f20000e27e80021c0fa00006ffe80001befa) (L 0xdfe800080ff2000003fe800000ff2000219be8000846fa0026013e800083efa0002163e8007804fa00020bfc800082efa040a02b68106c0afa040702bc800083afa) (L 0xbdfe800b866fa002e0fbe80060217a0000dffe800037bfa001022fe400b83cfa0000dcfe800405ff9001013f6800b81cfa00106afe80041d1f900006afe80001d1f9) (L 0xc3fe80020eff900003bfe4018c09da0004cbf68070809da00042c768023c09da00041d76806bc09da) Z))
def p11u2d4 := pageBank E 9 796 43 (N (N (L 0x1d00827e2201c0104bc40020020f7c800100413f1000200825e2000a0107fc418140209b88002804617100000215bb20000072b7c400004456f88001844adb9000004237b200001946f6400106c09ec80040d81ef9) (L 0xed9caf200000854fe4000010d2f880020040dd900070081be2003a01037c4009c0206e888070040cf1000000833f200011000fe4000802067c80010040df1040500819e2000401033c400140232f883028040d71) (L 0x80282fe200460505fc400980a0bf8800f81417f1002c0282fe2003c0505fc400080a0bf8800101416f1000505913e200200505fc4000c0a0bf880018141771003f0282fe2000000b97e40000886bfc800074c17f9) (L 0x205007a400000a00fc800001401e900000086bf2000219805e400042300bc80098040179000107c02f2000216005e4003c0200bc810280a0169000107402f2000801005e40004d800bc80304040179000102802f2) (L 0x1d86bf20000030d6e40000104ebc80000b09df900000293af200004e306e400038a1adc800038008da000002223b2000007447c4000010a27c800002143790000004d3f2000000987e40000019ced0000010b5da) (L 0xc02ab400007e056680000146ded00000f415da00000506fb400000212fe400000025fc80000280fd200000d81fe4000000147e400000e28f880000cc14da000001105f400002605368000004507d000002858da) (L 0x39dfe200040403b480008420779000201c6bd20008010d5e40010073dfc400100e28e8801081c51f10000003c7f20000df03bc800000f6df880006140ff2000003ccfe200004003bc800020807f900006080ff2) Z) (N (L 0x40a027a200003a04fc401402809e8805a05013d100080a03de2003e1407b4418442809d8800885061f100000069ff200008e0276400011c07f88000020e8f90000e79d1f20001110ff64000010aafc800200413d9) (L 0x20b01bf2000416033e400202c0cbc800b014197900040a01bb2000e14037c400007406fc80001000cf900008181bf200004f065e4000001a1fc80002d809d900005b01fe200000839be400039c737c8000020e579) (L 0x6f111f200002e05fe40020060bbc800195017e900035382fe2003e2405f640000bc0bfc8001890177900006102ff20000b905fe40000440bf8800701417f100000102ff200000205be4000c0a0bbc801981417f1) (L 0x205005b4001c0200bc8000806013d00070042bf1000402807a400680500dc800023601f900028046ff1004102807c400300500dc801400a01f1000045003f2000084007e4000a0122fc400280a01e9000007403f2) (L 0x206bb20000210d7a400000e1af8800002138f90000000e3f20010030d4e4000c581adc800000c71b900000d0e3720000001c6e4000c481a9c800037035b900001106be20000020d3e4000c0a1a9c80000fc35b9) (L 0x115a3e20000b311748000044f7f880000026df900000294ff2000000a4fe40000014efc80000159379000036017e200000717fc400000a4dfc800000814da00000106df400000512fe4000000c7fc80000007bfa) (L 0x557f20000043bf6400000986ed000001253d9000020011b400008f1d76800000904ed000001303da00000251bb20000213bfe400000828ec800008451f9) Z) (N (L 0x87027b200000704fc40002480f7c800046023b900000063bf2000000dbfe40000fa04ec80001f40ff10000042e9f2000008567e400102c09ec800b01c13f100080b03df2000008467e40000208cfc800000d19f9) (L 0x13833b200100e061e40000100cbc80000b81979001f12032b200005e065e40000040c7c800b8141971000001032f2000405061e40000040c3c801f8141939000052832f20008160376400580e06fc800b01c0df1) (L 0x41ebf200000b3d7e40000007afc80000d017f900001a02ef200009205fe40000820bf4800006017f900000c02ef2000000d4fe400003a0bfc8000000f3f900080702df200100b223e400038e0bfc800002088f9) (L 0x2e07005e4000001757e4000000eafc800700439f1000302006b400060700dc8000c3a01b9000189c03d2100e01804e400000400f68707c480169002f03802f200005a807b400011f00fc8000002ecfc800002803da) (L 0x3a5fe200008202368000104077900002088af90003020463400061103cc8000c2245dc8000194095a00003281ee4000403088e8000004653d0000001ddf900000048df4000000a8fe400002238dc80002f835b9) (L 0x1baf72001c0302168000c0854ad00019500f720000003d3f20000627a7c40000014afc800003808da000001812b4000003315c800003252bc8000002c1f90000110bfe200002711748000000b3ed00000886ff1) Z Z) (N (L 0x1f1203db200005e07be40002241fec80002d413d900001103fe2000022797c400001409ec800102812d900020d825f200040704bc4005c0a0f7880000081ef9000201824f20000041876400000e30f880000036bb9) (L 0x203030f2000004067640000420cfc800001c19f1000802032b2000004065e40000080cac80040841979000803832e2000007065e400000e0cb88000060197900000067bf2000076065e40000c80cbc80000741979) (L 0x500913e20c0a0105dc400024a0bfc800045417f9007f0282ee2001c0135fc40014026bb8800046417f9004a0802f7200940505fc40000c60bfc800401017d900000202ff200000405f6400200e0bf8800001c17f1) (L 0xe02005e4001c0400b4800201c3579000407402f2100e13805a4003a1f00bc80038300179000706002720000009abd2000000357e400b408016d000403802f2000016811b400002d03bc800005a457c800809c03d2) (L 0xc056f20000500afe40000ec15bc8000002d7f9000023057f2000000b4fe4000010397c800064072f900000033bf2000002331e80000012afc800000251f90000022b7b40000ad03fc80000109bfc80000112fd9) (L 0xc072f20000270e7640001ba04ad0001810b15a0003020eab400060410d68000c0807a900018840f720003038eae40006071adc8000c0e28b88001af4085a00035e81ce40000009f7e400000631b9000000cc372) Z Z) (N (L 0x81083df200100707bc400000e0f7c800001c1ef100000c03df2000018079e40000c80f7c80000201ef900085883df200002e07be4000001b4fc80018101359000303826e2001003079e400000809ec800018813f1) (L 0x110cbe200000a037e400001406ec800001c0df1000205019f200040a03364000836067c800101c0cf1000001261f2000002193e4000806063c8000014197900021f81972000102037e400100c0cac80038181971) (L 0x1400873e2003e4f00f4800008001f9000010002f2000327806e400080105f640000027afc800e80417f10000009e7e2201c0105bc400205a0b7c800400488f900006d02ff200040105fc40008020b78801681417f1) (L 0x3302005b400108000bc800d14c01b90000004a7e9001802006b400303100dc80000014cfc800041c03f2000000b27f2001c0400b6800744e01e9000000803f2000e02007a400102700f480000040179080701002d2) (L 0x20d855f20004070abc4005c0a397880028e64ef10000010e5f20004030a9e4000c0a393c80000159d7900001d8e5f20000023c3e400000815ec80000842bf9000003857e20000340ade400008215fc8000002d9f9) (L 0xe0c010b4000010667e400005cccfc800000199f900000058ff200000096fe40000012ffc80000026ff900001709db4000010787e4000000f0fc80002b839f900006a873f20000040e7640000421cfc800001c39f1) Z Z) (N (L 0x227bb20000074f7c400d14c09b880000c413f1001802026b200303104dc40000c209f8800701012d9000e03825e200080907b64001c120f7880000101fd900000383fe200100407b640000080f7c80000101ed9) (L 0x3cebe20000044cf6400000e99f880000c40df100180201ab2003031035c4000030c6bc80001840df1000001019f2001c040336400000832ec800001c65f100030201ab2000607035c400000806ec80001880df1) (L 0x82807e40006010d6e40014021af880000049df9000221805e400000174fe40008540179000280479f1000000ce7f20094010e6e40008940179000280587f100040a007a400a01400f0800023a01f9000420402f2) (L 0x50a06be20000045976800000193fd00002c80ff200000051ff2000000a27e4000008abed00002ac0ff2000004277f20000044d76400000e9af88000004eff900041d007a400080700f4800000835ed0000020f7f9) (L 0x7029b40000020e3e40000060aad000000c0f72000201828f4000403051680008061b3d000100c0e72000201950f4000002019e8000004847c8000001afda00000054bf200000a0af6400003615fc80010282ad9) (L 0x593f200001d26fe400004e4dec800009c0fd200000211bb400004603fc80000104dfc8007010b0da000e47811b4001c0410b680038080769000007408da000e02119b40010272336800201c4d7c8000062407a) Z Z) (N (L 0x2e032f20000042af6400000e55f88000088abf1000001155f2000a012afc40000086eec800001cddf100000044ff200085804f64023c0809ec80020e813d1000089813b200082104f6400100e09e8801081c13f1) (L 0x100a02fe200061405fc400009e0bf8800000333da00032e046740006420d6e40000b81afc8000002a9f900042c01bb200083a0376400034404ec80020840dd900040381ba2004207037c4001c7406f880038d40df1) (L 0x500a13e20004010afc40008021578800280473f10005008e5e20c0a010adc400140278f0800043c03da0000e4807e4000001a1fe400012801f9000112402f2006602806e400041100bc818440a0199000035803f2) (L 0x20b01de40004030b1e800000153fc800005051f100000a1abe20000810236801400a14e9000f8502bd100000002bb400004005368000080fe7d0000100c4f200002000cf40000d60a7c800442815f8800185035b9) (L 0x20c028b400047e052680008146d6d00010f414da00020506db400000a0dbe80000141b6d000106c6af200020d895f200000212be4000004d76d000000850f900020501da400041b03bc800080e287880000088cfa) (L 0x2081fe400000829fe40000009ffc800000862f2000018a7fe2000018a15e40000309fbc8001060627200006e8c6e40030317ddc80060629fb88000001f1f9000001185e40000617c7c40000014ffc80000105fd9) Z Z) (N (L 0x7e050081b62004401037c428040c0cb880040041979000e00833e2002001065e40090020cbc800280419f1000500832f2000a01065c402940206f8802c804197994050081b62009401066e4013c0206f8800a00419f1) (L 0x5059aee200002c35fe40000cc0bfc802481417f100030882f7200220505fc4010c0a0bf88000002e1f900005d82ff200540505fc4004016cfdc800282d9ff1000005dbff200011e05fe40020280bf8800f85017d1) (L 0x205005a400041b00bc8038404017900000086af2009401005e400000568fc400085a0179000104002f2000500873e200040300bc800080601b902018140272000201804e40ca80500d8800087e017900018140372) (L 0x2d01fe40000022d3e80000b415fc8000020e1f90000029c3f2000000abfe40000083cec800001c79f10000010f1f2000016147e400580e28f880070102cda00030205ab400061603dc800001416ed00010282cda) (L 0x1115f200000a0bf48002836056d00010144af9000001011b400000210be800000407790000008687a00000131df200000286b680000045b7d0000008b6ea000001060f40000021ebe800003a0a6d000030414da) (L 0x3d17e20001d503bc800000e7bf880038a01ef10000dc01fe200003a147c400035007f8800001de3f1000040011b4000034b3de400006852bc80000106fd90000038dfe2000008295e400031652bc800001083da) Z Z))
def p11u2d5 := pageBank E 8 347 43 (N (N (L 0x3a01de2000074023640000e83178800001155d900005501fe238080104b440010020f6c800500413d1040a00825a200040107bc4100c020938800000349d900000068fb200008d03f4400011a22e880020d81ed9) (L 0x340282ee200820505f8400600a0bb8800501417d1040a0282da2080605059c419500a0bb08001814177100660282ee20c220505cc404780a0bb8800205017d1001f2782fa20000421c6e4000cb81a9c8000012fbd9) (L 0x28e2720000042756400000e4eb880000089c790000000e3720000045136400000ea27880000114359000003a86e20000043876400000e70f88000008e0f90616038a2e208060a0b168100c2c073900280502bd1) Z Z Z Z Z) (N (L 0x30383ce200000407b640000c40f78800506c12d900000503db200010e07b6400000e0f7880002e808d900005d01de20000045676400015807f880020581ed900160383de2000004467640010280f6880000e81ef1) (L 0x181882ee2000018685e40038080b6c8000020f2f9000405911b20000042236400000e44788001810175900030382ee200000405f6400016a0bec800002817d900020502db200000238be40008060b3c800201417d1) (L 0x30506cb4000403129e4002836156c800002872d90000020e5b20000071cbc40000089bec800001d37f1000002271b20000074e3c4000c081a8c800181c35310000040e27200002c1c6e4000048389c800100c3439) Z Z Z Z Z) (N (L 0x2637b2011e3a04f440000097fec80021601ed900041d03da200082107b6400100e0f68801081c1ef100001883de2003004079640060620f3880022c41ed900b10383de20c085804d6418107409a880018101e59) (L 0x400911b200140105f4400000271f8820500416d10002009c5e2000401223c4100c020b38800043c17d9000000dc7e200083a05f4400100e0be88000010f5d90000039ebe20068a605dc4000000d0fc800c0101759) (L 0x20d9b1e200040a12b64000014257c80000284ad90000129bdf200046c12bc40000046c78800506c0ed2000203895e200000226be4000014466d0001828db5a00031e82ab408060a36968100c7a0a2d0001828367a) Z Z Z Z Z) (N (L 0x700832e2003a01065c4009c020ce888070041871000200831e2000401061e40008020cb882028041871000200830e2fc0a01064c40294020cb882250040cb194050083262008001033c4013c020cb88001004aaf1) (L 0x233004e4080611008c80002460179000000471b9000200869e20c0a010d4c40014024eb8800100478f1000200b0de201020400b4800001401e9002002802d2004001804e438080105b440020027978801681016d9) (L 0x5097b200000712fc4000004537c800002882da000005115b200140512b64000004697c800116d48e200022d9a5d200000a2db680000145b65000c028365a007e0506d3400141b1ab48002836256c80010d44af1) Z Z Z Z Z) (N (L 0x234ba2000000ba7c400080206788e020040cd1000a0081be200140103744102802067882050040cd100021a819e20004014c3c4000802327882018040c71000500832e2087e01032c410040c0c3880020041959) (L 0x200871e200060a00d48100c140139020182802520002018d4e4080654009880008060139000100508f1000a00857a20814010ab44000802397882018042a710605008e4e2000a01675c4000802787080002cc03d2) (L 0x214fb200000729fc4000062f6788001061f672001818dcee20030317b1c40000c2f77880000109bd9000003937e2001c0426b6400204e4d6c800181cf77100031d0a2e23806042c1680000141b6d00000084af9) Z Z Z Z Z) (N (L 0x21f830720014160376410282c066c820b01c0cf100040b032b2002c07065c400082c0c3c8000100187900003981de2000073023640000e7797880001c80f71000039012b2000072bd5c4000008a9ec80002a40ff1) (L 0x286805a400045b00b88000830013900010f402e2001d05005a401820a00b481060140129023f0280292043d050058400141b00b480008022578800135c02d20002050d5a40004b300b480250140169001682802d2) (L 0x4ab7640000095aec80010106ad20004039efa2000007ac7c400000f59f880006100ff10000c001fe20001a503f4400000852ac800001ca571) Z Z Z Z Z) (N (L 0x403832a2004207065c4001c740cb880038d41971000018832e2000061065c40000040c3c80070101859000002032b2000062065c40000140cac800001c1971000205030f200040a061640008360c3c800101c1871) (L 0xe02005a4001c0a00b4800140253f0800102802d2001805006a400fc0a00e4800001435e9001982802d2000220805c4004c0a00b480008a0017100050b002d2000200915e200040400b48000868013900010058ef1) Z Z Z Z Z Z) (N (L 0x25d7a200000463564000062c6b88e021600cd9000a3681bb2007a0a037641028da066c821e8280cd9000a0d819f200141b03364000014986c800002864d900042c032b200083a0656400033e04ac80020841959) (L 0x53f9b400004077be4000028eef8800005071b9000002277b20000074efc401000801690000010f7d9008002005a4001c041ab480074080169000c48002721c1802004a4005c2700b48009c021ce88e018100252) Z Z Z Z Z Z))
def p11u2d6 := pageBank E 7 63 47 (N (L 0xa0d830b2008141606164010580e0c38c3d050040cc10000a00a61a200014011934400008020c3880e0200418510000a00832a20081401061c401028020c28800010d418710043f00830620089401060c400100020c38800050041ed1) (L 0x4009e5a2000140138b4400028024468800000c5a17100000021e5b2000000a38b6400000b8389c80e0216018590000a36832b20007a0a0656400000ba0aac80000008ba790040a36830b20087a0a0616400008ba0a2c8000506c1879) (L 0x305094b200000041c464000000e389880000008703900000053bdb2000040129b8400028820161000050048ad100002009a5c2000145b00b0800028022568c031e82802420000a008e5a200806010d0c400014023898800010049c71) (L 0xa12b640000014536c80001290d2e100000051a5b2000145b5230800028b66964800050d44ad10000a0d9b1a2000300a12964001f814254c800051b04ad100000051b1a2000140712b4400000144d6c800018284a79) Z Z Z Z)
def p11u2d7 := pageBank E 6 11 47 (L 0x14a434b040002802536080005004d2c100002008e062000003d2ed64000087a5d2c8002e82836590005d05006a2000045d009c61e828020c208022e8280251)
def p11u2d8 := pageBank E 5 1 38 (L 0x21e9740241)
namespace Cp10u3d7
def R := chunk B p10u3d7 (fun _ => none) 0 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d7 i n := chunkSafe noNext ok
theorem a0 : R 0 2 0x29041041a41041041 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d7
namespace Cp10u3d6
def R := chunk B p10u3d6 p10u3d7 2 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d6 i n := chunkSafe Cp10u3d7.safe ok
theorem a0 : Q 0 0x20e1b48083b6c0800140000040800000100020000001e01003c100d38100108034c4000000700040800e0edb6 := by decide +kernel
theorem a1 : R 8 3 0x290410411e8207c24f003c09fa4104140560da23b805849f4820823d06d085c007083 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp10u3d6
namespace Cp10u3d5
def R := chunk B p10u3d5 p10u3d6 11 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe Cp10u3d6.safe ok
theorem a0 : Q 0 0x248241041288200008415cb6597e8305c1fe000000010b6d90000000000000216db20000000000420c0280000401083012040092000000148283408008ec14924804004020104005964820000924800000000800b2c90400012 := by decide +kernel
theorem a1 : Q 8 0x80402086a552800100000804020821a954a000400002030100220cc31db0e901c600e40020020402010434408a552b00000004020821a20452a9400000006020047230b010c31db0e901c600004012400000010080a02db288000004011000043d16e35e1061060d := by decide +kernel
theorem a2 : Q 16 0x1041041a41041041007c48c1b41a0160d030180f802278001008040063000005c004164e00000000040206db0cb30aaa036f029a76d8164e0e6c171b0cd073608cf000000008836db000b00720010001e008000b20000004001807804008100840d310000001c001004007001000000 := by decide +kernel
theorem a3 : Q 24 0x1360000001000302fc0000840c400000080000d800b3000000000c0800000020d20820804e2460da0d00b068c09c000800000020820820d2082082080589183683402c1a06000000c01000000 := by decide +kernel
theorem a4 : Q 32 0x70208c08209cc100de900804020020804100dc000102900010bdb0ed4b8ec263b39b0cd61d5f618cf000000044db600027000020000200a60002040918b71a0161060d000000008836db0000f80390008000f0002f000046c00113c00000000000089b6c0089e00004000 := by decide +kernel
theorem a5 : Q 40 0x2082035f0fb859d7168b413410440402290450c3ee16ddc5a2d04d0402080442c1019c3ee16ddc5a2d04d000c5dd8673d6eb40370fb043ec0006148000482084810482412487681412a000024104240820904921da05040000494c820904104824518748305201b8000 := by decide +kernel
theorem a6 : Q 48 0xa401e87def448c7a0d000029007a1f7bd1231e8369a7607d041b82fb6184c19183e820ec302ee0e6c3398718398233c1076d817716b0c261c601f83e838104604104e60807f48040201024041040201f8030205200400034a40000cfb859d7d6eb75a0d := by decide +kernel
theorem a7 : Q 56 0x1013c52820c0ac1b404c02c1ae9a7648129828304e6c3abe0e6c119e08418c081480020002000400021e8a1e1fe01607f835241208209451000008e27b2872cbf01e0b839c1011c10760531e836809800e10604066c0019f6c3f748f7bbd0681481e87def448c7a0d := by decide +kernel
theorem a8 : Q 64 0x8001000002b8f4067c6bc01f083068202b80453814c7a0867013005c0e7040007a163e52e1b784183582010468c17785a970c9c14c119e08236c3460e6c3098cd8418233c1041148290298f41b457700b0682082105482082901fe3d06d06bc02c1a08201013e90410520831e836835e0160d := by decide +kernel
theorem a9 : R 72 7 0x42c60691d8000de8ecebe371afc6bf1a0800140000043d16e35e0161060d040000f42c7ca5c36f08306b0418580a5c7a3b3ae0d15dc1a080001e86bf94b804e0a60d04110110b03b040ff1e8edbb8341af068208041c2160760835e3d1db7706835e0d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9)))))
end Cp10u3d5
namespace Cp10u3d4
def R := chunk B p10u3d4 p10u3d5 79 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem a0 : Q 0 0x4218604ec09082016001002e904b6db4db018000008321a0c2008202e00009080008040d810f621e039e44e410c24900801004020800b211040013d96c4c73673671403c5c9a49205449255205440a91250b562b0159342b473498e6cf9b8680154010102800014c7a2dc79e1061c60d104000020505610a01e14900800810810820810416da5884ca8298e440681000008142d85001c2910000810810020810416da5884ca86472203a709209200f0004280384900800804000800b2c90400012 := by decide +kernel
theorem a1 : Q 8 0x43180bc0000000000200026db0db00c8043016602d380010c080402c6000000000000001361b60000002181008010c003700602f000000000216db2000000000c01202a00142081c000009c0810001002056c4e2762712012120484000020c0000000216c064000b300000002700821060400e0865982020a9a40a500032c03800000b820601f00016300227a0800420c048100248000000614a58029028240000209048b1daa08301041 := by decide +kernel
theorem a2 : Q 16 0x55004040a0000008c7a2dc68341a0562000043040645a1800100a8000004000002082900004020400820082db3304c832040484808001000820a40001008100200145b66609890c80812104804000028e84920100804120020024b2c90490010542080c00000a20144c00000a20144041005cc40282cb1b193e940b8d5c0ba502e940800002c10c11686000401200000000083180dc0000000000040004db61b601c602cc059806808302010001f := by decide +kernel
theorem a3 : Q 24 0x2480400402010400596482000094f65b161c0dc1628ac511a4800000000800b2c904000129ecb604c0bc16294c54bf4904824220a01fa490482082510400010863f3d96ca79e8371c352412008e82807e924120820944100004278e7b2d94f3d06e3868c08e800428100004014c7a2dceb08308306a410480fd049208208288200008429c15cb6509a0c170d69243b4815121da05440a9144c31dc1dc40c29c15c39993bad079b8680820082020100000008c7a2dc79e1c60a60d := by decide +kernel
theorem a4 : Q 32 0xb2c100b2c32c165805974d2cb00b2c020114b2c020d2000032f939fe647cdb333566e334d041008658201a69658040201008041a4000065f273fcc8f9b6666acdc669a06008041148000063073e2462dc68718341b4ea742d978165e06961d20d20d20d20d20d2cb61d2c361820b2f939fe737cb8cd5cd317cd9a680010cb040042a0000162462dc68718341a00000000000000036d86008601204008600004000020502142920000810810020810416da5884c48b18e4404309248209041249048208288200008415cf65b2a63a0dc70d := by decide +kernel
theorem a5 : Q 40 0x24180000120c0320054d200826c12d200009013c0800030402c021800000004020124000000800800a0278402028096d944004800596080432c100d34b2c02cb0080452010690000197c9cff323e6d999ab3719a6aaaaaaaa0aa0d2cb4aaaaaa0aa0aa0aa0aa955616ad2a820a4df59b4e3469dfe6cd35555555505506965a555541541541541552aac2d5a5504149beb369c68d3bf36734d0596080596016586582cb00b2e9a59601658040229658041a4000065f20be647cdb333566e334dc0020c60104600000500b12316e3438c1a0d := by decide +kernel
theorem a6 : Q 48 0x100800003f80821819c1c06482c06882a552802000805400004020020100000770821817c1c06482c06882a55286000402a0000201004800fe10c0ee100004020104352a9400080000406190c340b0c30586142c64e112514403115862704b1336170bb65898000081000003780441815c1c06998239c0616088b1da2e918071803900efc0100020110c30378186c3034a07520ece35b68b6185030c050003384302f8410080410d1022954ac000000861815c0c32d802c81a940ea41d9c6b69b0c2ec06c80 := by decide +kernel
theorem a7 : Q 56 0x5208538301041a410410426f8cd871826865f19b0680104080820000008c7a2dc68058418344000086010c10c000000020100006184f81890391aa606097010c00000008806db0c002c01c80b3004000478100800410200410c90410a552800000000000000000032c0c28008042db0d90001202a00002020000c00478000000044db0d80087000020006009000a19028401c000870090a800000904900e2762713b1209048048249 := by decide +kernel
theorem a8 : Q 64 0x41c08281a414082cfa620530d86c31d820853820c05054706806f459a106041800001060000a082d3480201b04b49000041002037c021504000854000000162462dc6871805834020826300000804100b12301ce0da0d00b06838c6080df041041a4104100b01ae0abc1b41a0160d0035f00480a8000ac83800000c8000201036d813990cb219641201040678208041186040201a410406380589183683402c1a082300bfc127c100d348538040201008a41a400018cc616e15e4391b8ed219a430590cd := by decide +kernel
theorem a9 : Q 72 0x182082042002c004025c7a2dc1300b02b068006034cc0e46030a04000000001100db6181200638010068020000803200023e08010408008401a62000002fc001011712316e3420c611f01020114c00049f0810043c48c5b8d00b08306800840804206988000049f0004041c48c5b8d083030042042002c00403fc7a2dc1300b02b0680006188b81843c0e461070307f8100000001100db61810c00b7007201a0080008f02001ee02a3e1950ae185130c34cc2b86144c18659ec3558618659ec365e61967e2cf2cf0afcae97077e2cfc2967963ecb1f85c23 := by decide +kernel
theorem a10 : Q 80 0x180000030044036d860039c0080218020004010001081001081a620000037c001012712316e3420c01270060000000000089b6c000d7000020000180080d00000000082032c86000404cc00004032082a829020aa0a042aaa40a1daa3b54104183f60d00ff49a0d9c1055052055050215552050ed51daa0820c1fb068077a4d06ce00030000c000085b0190002cc00000100005982004102002100698800000cf0004027c48c5b8d083 := by decide +kernel
theorem a11 : Q 88 0x14ea742f02cbc0b2e961d20d20d2098e906906961897d20b0c107931fe427c84cd36e6eb327340208263008101043ac04c04c7673068e18341c63041041041618068758098ece60d1c30683010410410461a00402c306b0eb0131d9cc1a3860d0411860cfe083182c361897804020161b0c30c020006b31f2184c2673219a43e190cd61b0c4be534d281a6905d6084c109826a2c260f0e9340000c00000000001000136d86d805a70166032010c002c6040200c8000418c05e00000000001000136d86d805a7016602cc05a702c604020163 := by decide +kernel
theorem a12 : Q 96 0x24924a6410482452490e620820828a3c425900b2016445d20c122027e041c882249242ae8208514f490410902410482490ed0282540000030000a00828a38180028020144147608800a00384df0c30028a00b03600204fc000039a0309b838618602918000040003040000613708041608ba50c0000008049248152965c43b40a881e545142e983b80c75c09c399a69dff0d1b000216202290033f8031af04c7673c6e3cfcebc6c820824a69658044101a441033f800014d6284f9399a68bc394d := by decide +kernel
theorem a13 : Q 104 0x10412cf00010114305ee139d1673168b41341c59e0822fe0820820805ee15fc3ed1673168b4134106162ef010410461a0040201438a187dc2ce62d16826820c2c5bf0c171c11802010081670586c361b0c0200050e50e6aefb3173998bda62f689f9a30b38c0cc36d80a18398b51768b709be15f006080030af8408446180d104322e9400002492490410902492491cc2410414157482480a90890ed0282480082a10892490410902492491cc20820a0a7a412405484487681412400415084 := by decide +kernel
theorem a14 : Q 112 0x248061e0920160904100b2170b060880b7800014a1c57d9df9fbdb68b6c3442c61e002685d2000b8e00c50f9f70b39eb75bad06c94c8208208201642e90608171c0000a50e2becefce76da2db0d800005000a60002116c22100005a18a73b6d66d82af1f700000a0014c00013611080002d0c539db6b36c14f8fb0451801400030c100000e167c34a30003272e4339db6b368a28e2bec0c00028020afb001000805100a05647608800a00c2bf861a5000160040bf841001685d2800350f3ee1673d6eb75a0d := by decide +kernel
theorem a15 : Q 120 0x14a40820004104308241038148248b1daa083010410848000000a40b0004169800020d848200050040240000208148008005041298008841b08200050048bbd867d8c07791787787791630afe070db61a6db6c36c6e042000010c0208645d286000000402005170a00028002644c00010640150ec10000285939f0c26940080a20924a641041208201642e9060805fc0000aafe2becefce76da2db0d920900b04900b0482080590b858304405dc0000b4315f677e7ef6da2db0d := by decide +kernel
theorem a16 : Q 128 0x120821204120904921da0504a800010472d898e0cee31456bd48208481041209243b40a08000082396c0982fb8c5f1af64a641048208241228c3a41829033e0000539716db984c15dc628ae7a0e0411810411a7040cfd2010080400410088987da2c261c6065c1034e00185200d13c7304279c78e78e60d040cf80002052000344f5a084f38f1cbe18f1e800819700000e790c31e0e186180a46000002000182000030c784068b045d286000000000402 := by decide +kernel
theorem a17 : Q 136 0x148235e8200820823b060f409b815fa4262463d1e8008000180a0241003040801240000000108000058609174a180000000048080408192040c011ea58000209040a0922c76a820c041040c0000014200e000043240400040036c4ecce0091190cb2920821204920820a0ed028200200411c39c3983fb8c539a3524104240920820a0ed02820020044bf873873077718a7346c94c820904a6082082b0e90608069c080014e5c539dcc260dee314e70d := by decide +kernel
theorem a18 : Q 144 0x124815124954a24814a24942d5a5020af50aba7daf6472382b4920544925544902a24942d5a5020af50a7a7da09c8e473d4921da40a890ed45102a25130c774a046bc19ec1478fb32709c8e4705600e38010081d960001bdcfb61fba47bdde834064000000603d1e82f7c131231e83406461c700002903d0530fbc13055e0abc1a30df80060000000291e8f43ef04c48c7a0dc30db8002278000008040235fb6c30007bebedf6484c99193e90cd := by decide +kernel
theorem a19 : Q 152 0x6148000d13d1305d7937f14f2c78340430000037ba860baf7ef14f7ec1ae0d000041040045b6822038e00005f457d98fd91c8c5f61b04020140820104820022db41101bf00002fa2becc7ec8e462fb0d8201cf0208041208008b6d04406dc0000be8afb31fb23918bec3430c73c0004076002278037b9f6c309e91ef77a0d8340000008008b6d04089e00005f457d98c2723918bec340830000020c00105014a69000036d20d2a000104 := by decide +kernel
theorem a20 : Q 160 0xc3ce000010080400000814c7a2879d6016185c1a001861806171a0180000c3000000004300040000000000000ec86000000008600402920100080804100036d34b00005f45a1f2b0ffb058a01e2e4e48000000008001b69a580002fa2d0f909fec1628038a53482090efa0828920820828a200003ae214e7b287284c23c170c1c0040eb80400001131e8b704c0438298027030c28000a101860008100c3618005050185176945184028a00144 := by decide +kernel
theorem a21 : Q 168 0x41041e81008230c32081a520530c2e3d06d1c300b068208c081f0c07fc1a691f70080402010690410000920ca643f465ed21f0c860b219b4823ee810011d82920b1e07bc1ce9e18cd865f06a482082410150410ed028200002411c11c587fda6f8b9346a410412080a820876814100001208e25fc75fed37c529a3648040001009040005b682203ce0400483be2fa2d0cc663e13e0b14c7e1a000005b2000002deea1b0d61f02f08f08c1b80040001007a0a62879d60160460d := by decide +kernel
theorem a22 : Q 176 0x1043e3020520000689e398213d9bda3c3de0d8302082030c18814c68c1cc76130cbe197c1a01042e024080124000000008c7a2dc79e0160a60d000418d000000000003b21812000000006404032010413180004120231e8298368e18058341c630410b8208208229052083053055e0da3860160d042000010c0688645d286000000000402182000030f78408c1021174a180000048000640402 := by decide +kernel
theorem a23 : Q 184 0x200000298f417be3402c20c1a312b80010000014c14c2bfe7580d70530682082103482082079c0df822ee093c067820f03000000600800000a63d050f8d6031c14c1a082010690410411f81b7045bc12380bf040e060311f80005e70080402003180002371e8287c6b016e10608244e00000000040206db0cb300022f2cff62650e59e63e59e15e59e53359b4d3b0244e090f8234ec312f0429c11f7 := by decide +kernel
theorem a24 : Q 192 0x14c10410402c10485d20c14c044e00020ba314e5cefcc7d51ce7c529c364a641048208058245187483052087c0000ba314e773099b9b14570d920000000940820146db6800000afee2a0ff2dde6ae68a09e2c17a4800000020101405b651000013f7107e263993b8c55bf14d024180000120c03204014a69000136d20c480000412f84142c05820001961f7a3b39e371e7e3cfc68000c0800000a63d09cf826039c14c1a083482095c0e3822fe097c06f8217 := by decide +kernel
theorem a25 : Q 200 0x189bf00002103100000020231e8b71e780584183520824104924104105104000108539ecb65e1a0dc70d920100004024100016da65011f8100120ef8be8a50e633588b9cf8be38680009b00000179c0037b8a1d866bc21f8478a60d920000000020006da0d02f3800482fa294398cd620e73e294e1a0008021450000c600118f41fbe098341a05600006c00598000dee287619af07fe0efc5306c900000000100036d04d01338005f454e731ac7ac79cf8a5386b := by decide +kernel
theorem a26 : Q 208 0x9248152965c43b40a9103ca8a285d3077018b0f0d87334d3bf4c746a4920544925502a205489285ab1580a29ad1a39ae19b39b3c35208212048202a09243b40a0950000208e1ce1a6e6c515a35208212048202a09243b40a08000082387381337362e8d1b2412016092016534b2c022016034880f30127800014c7c5f793f734d14f3e53404101140000008c7a0fdf04c1a0d02b9209013bc124105a6965804402c069101e60247000029ac5f793f734d14f3e5341004400000e78187c4ee047c1378047 := by decide +kernel
theorem a27 : R 216 4 0x92000000002002c84410004f65b386833671401c5298100000814f18428038524000102102004102082db4b109951631c880e9e4820824a6965804402c0691018097c0000a79e2fbc9ccd3454c794d9201000040208001b683404ae00120be8aafe633cf12739f14570d = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27))))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk B p10u3d3 p10u3d4 220 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem a0 : Q 0 0x1c30c1901604e03000ad82a865a02981581583980dd61061c60d904d2a602e2024410500f0a06c415d0a24c49000008141584280385240200204204008204105b6962132a0a639101a209209891041496140d882ba142d8100020a20420520000810810020810416d89884c48241220252007496a8590670369242a15dbd4754290a8551d5092895da8ea849263a4aae06c3724924820824414524104122122104824414425900b208292e285b0857629b301d20bce21295414c722036492492082091051524c80990415d8a4220aec52192090410515c424521100b048828807482f3884a550531c880d104020000102082924d88820a4b0a4220ae8521900105102102004102082db26e2132a136391026e490982c15d82bb03724b058296e424c160b057642492492e0ae930939324574955c861 := by decide +kernel
theorem a1 : Q 8 0x4304f2592492492594192eb2682381fe2c929bc40dd9c7566125145125145d4612492556492ab2612492d96c974b64aad5692692554480bd2404eaa49c512aa24966ac5600f86ca61bf457686e0dd06e3017350490178002092402004010002002c8441000429c15cb63adf3df3c50071726924924154832908924924154120924820820a20800004f5e8a6bd56a75a0dc70d4906d2492a9013a05449249240a8924aa40a8815224916ac56028a68a68568e69d6f9ef9f0d024800000180100128104824d86180005c98a2b1457cf0da744e2d138a6820601f003282000640002a80202050000298298158b73ac20c38c1b802b005028100104a08001168180a63d1681580dd61061c60d := by decide +kernel
theorem a2 : Q 16 0xc3087031202cc607f0191890266303b8100000083181bc0000000000040004db61b601c602cc059806808302010004f001bc0c88c48672219d04030c4865e05f18909bc2858621865e1890d3c2848928928923128920928ac4e27124c6f124aac32ce270ba12ee249067104904c48820a20a830a06c415d0a1a04009020820420520000810810020810416d99884cc86432206400080402200010080440089d8040230b301910426c6c41088c48213630b040180c06080180e901c604ec09d8068083020100047000c30c22206270c46270646270646460800008c0af8021a620cb30402011040180c06080180e901c604ec09d806808302010003f000c32cc2cf121078a0f02f8c288002be1b109bc884de144c32cc4ef6211c30a200f101e3b104ec40603c4078e27187638a0f638bbbec426d3785c49785255785d8e206e001862433891890ce144030c484de443385130c4313bc3121a78511125125124625125125127124be7e27124aaf124aac32ce270a4bb8525dc492ab000c30028805100a20180442205100a26180144028805105740608c440283881412763a502ec44440a292c0a2ba0515d028a4b := by decide +kernel
theorem a3 : Q 24 0x600014410402880502e000142028420b806401421020182316101414051314f4a05c68174a059a8145740b1d028a4b924924820824414524924120820a2b8848a434932016410576290842bb148441209105100e905e71094aa0a639101a00186244c34a39d28e40c30a8e444d28e74a39c30a63097130d28e74a39071100748388c74b4e3a51497b124b7a515dd8cae1fb1d8e97632492c160a5382bbbb82f85b93472c160b21d4574b72c160b05d6438e3892e0a4b90e25394555cae1e2eba8028180005104100a20140b85000159158405085d70005028420420a03045cc2028280a093b27a502e08f02e240b1d028ae8163a058ec924920820910514904b2016410525c52110576290c920820910910805824414403a4179c4252a8298e440680110ce190986189048b41cf0d285861823c1b8908e44ea122ee2423890880d1080603018c4827228e463b8950e472391c8e271292490b248ea0da490a8551d50a42a15d75285d2513aa8ea849263a4aac575d := by decide +kernel
theorem a4 : Q 32 0x2060bf00328200080f0000aa0080814000003408c1a2dc13068340af005600a0502002094100022d0208208118f45a02dc0613068340ac0070c30640581380c002860aa196db01183468c1cc0613068340ac0a05030a00028820820a00b80a00142028580005084080a200c1063080a0a02898a7a502e358174a0514960515d028ae81612c0032230a05028805104140c00028405080a2600014410402888a209100a09205049c4e240b8902cc98145740b1d028a15e92490b240dbb1d19a490a857af53541b48542a8ea84944aed475424922853a84575d1048e2e04800028820a330841241032208c8ac4105dd85358000040840a9820122102d84d889a51208058e891d1204f8924104a20144105258503610ae850b620900800102082920100102102004102082db4b109950531c880d := by decide +kernel
theorem a5 : Q 40 0x92410822819e1248211040541208768241200211282382b8738eb057cd8a2b14d030002a10000208039084000015050040c43cb61873021c8e65abf97d96dc5d72f8f141ca682060c70000ca080640010401040402000000298118298b73ac38c14c1a924104090812104124800a81000900020828820000114d14d7aad4eb65c70dc630400c802814202e040000080b480002011b618001935911d8fd31dac84d97cf64a78454e11020c40a00082208045aa0c0410408c7a2d129e0375871829834006018604e820cb0646022d845b69b602305305307301bac38c14c1a060000200050700000800080403b667027004865924a78ddb90ed24264be7939324d := by decide +kernel
theorem a6 : Q 48 0x4916d24121074104924904120824920904105104000109e382b82b96caeb41b8e1a82483fc0010a1ee12402002010002002cb24100004a4d3c71796c0983782c5158a23000c00028820805100145c00028405080ace000a05084080ac80c118b080a0a0289a53f4a05c16e05d281612c0a2ba058e8166a00a06000144104028805146140005645610142175105c03200a108108280c1173080a0a02824e29e940b8d02e440b1d028ae8163a0515d000c00028820805100c30a88028405084170000a10810144018231080a0a02824ec74a05d8e94502cd40a2ba058e814525a4904905330ef4832904924920921ca4224140d74924104105104000108538f5f3d96caeb41b8e1a925330e741bea06ba4833f95145ca8a22190e10e16c87e32992fd15da4b75a0dc64b3404804000140d74900000800820b20904800804a3d7c15cb604c17c162bb78a6b := by decide +kernel
theorem a7 : Q 56 0x2cb028240a19028640a0902e0596090190190091480000061b6000005663bd905f323e6d64d65c6c9b82a7005509500000a09504905504100b1231687180cd0e3068340050c00c09181200b8000ab96caedb0058058cd87180cd0e30683441000008141070850ff0a48040040840841040820b6d2c426540638e44017e288c5f45b4c706e10ee302000010285b0a07b8522000102102004102082db4b109950c8e44101e1214462fa2da637583fb8c5298a6814500600014417c623334e2082802e028005080a1082e0001421020288c30418c2028280a0922bb8a7a502e340b845c0b0360515d02c740a28878006185440144028820a06000142028405130000a2082014445104880504902824e271205c4e245028a4b028ae8145740a292d24924916c20904124904108824872908904905104000108239ec15cb6575a0dc70d := by decide +kernel
theorem a8 : Q 64 0x2aaaa9355555555555515f541555157541555555555541541a59695555541541541541552aaa2d5a5504140b40b40b4e346cedf3cd341041c30c09c16141270c300551282a80402012490812492da20824a20a44904804824860bc5c43a2e344d45c689a89a060000cb5980082a8002b00000008044b82bb60166b34980b30102d48d5a8d5982d66e334d05960aa150450cb598a7822865acd2608a051c11416582cb0b30596166098c32d660b2c720b2e9a596010080402010690000197cc03f20be647cdb333566e334d65b2d66cb5989f98d6626ecb12f65b2d9624e436590d97cb2d66cb21b2f96590c86432190c87bb80780770f91b8ed70f35dddc669a082082010a820165bbf893805504030020100814100ab4b2c10a834aa02a0294759b4e346acf36b3cd9a6a49040108208208255040100c412a8b63b40d21000405c91c71c3666e3799aad040c23e0080f000043040a0000865820021500000b00b00b16e3438c1a0d := by decide +kernel
theorem a9 : Q 72 0xc000b30cb5432196b3dd80082a80166150430a80005985410c1201cb3cae59e276101e166086199982e672399dbd33566e359b8cd3555555555566cb1374aaaa8abaaaacd595555559aa9559ab2ab01eb30d82c372371da1b35c6e334d030000015082a08200000a250a80004084093b6da5c480086093182cc6e2f8bb4c66b8dc6f335e668180015028028401c00218142cc0000241200073389cced832090c82417339190ed24d263bc971926820b2d960aa0b2d97bb008598216608069a56601008a010ad2a8218228218228e411402010690000197c82f991f300fcdad33566e334d0596cbdd83482196b31670432d504020b2d96080432c100d34b2c02cb0080402010690000197c82f9807e417cdad33566e334d030000143205001c00598043028000640241201cce0ce27601904864905cce4643b493497192e324d0550555550450a8228598228941141541555042a080596102aab00201008541052a000028ef40b52356a3566e334d := by decide +kernel
theorem a10 : Q 80 0x3219006bf0c82c340b0a5118e79931b099d71219cf32469c2661cf3c5e798cd30b0cb8c2859e61e74bce940300bce958671e69e79cd72c73c2eda679c16fdb0d8619f030db0cbe030181187003d807d319a603d8073b19100364614060301e003070d9c7b647699ecd3d96786176185185d89d9a780b80a00140b86000810144028170082000a26798173cc0a190288cb6c215da410040501463b0480b9a605028140a058e8166a00c781864161a05890c879879e798cd30b0c38c28586413cf5c34c58bf841a6f3a5e74a01805e74ac4d24e71e69e466b894abc2ef85c4e27131dc8cbdc9213091457606c592131982b6e6a28bfc451460aec84584928bba92ebb057498d9248aeba0044338618682624122d073c30c30a1617706e24238908e2423a12e848ba030180c64406b1209c8e47228e472389c4e263b918ea49244342c8ea0da42de9228553550a42a2ebb2475d45145455a85145177515d15d5526aaaaaaaacd962ce9555515f55549acd595555559aa9559ab2aa23eb30d82c372371da1b35c6e334d := by decide +kernel
theorem a11 : Q 88 0xdb645ec8be98d33c8bfdec8b4461e708b6461760301861801830c76c3c1860e1b02f6c4ed33da67b2cf0c2ed873c6146176c76270170140a05028173c78173c78143205119742143606010400144c30004085740a25208020280a31d82405cd3028140a0502cd40b1d0b3153033c78c82c34084cea600efe0cbcd30b0c285864161a059e61a74d4e940300d4e95b104e05e69e266bb14e1f8d785d8e276335c4cbd818947220b2310150a801059a6190410010c2a0081024221526f61546104821844aac2461002a0aa0040ac43caed88795043043043100fd81911890ce251c88670a20186242b875c33873c6144c310c2b91043c30a2224a24a24825124224a24e2491c7c4930e27138925578525dc4e1407980c8a46fc0c43410c36e0679a086218133000080400006bc0410c31e0e0324160344152a94300020150000100924924ea483692410a054828ea483692490482484092492082082482480b20920ec760c0920040a88200110ce4464161a04061890b0c2858909bc320b0d020cb28928a44024a2b1209c4e271335c4a55e270b89c4e263b8997b := by decide +kernel
theorem a12 : Q 96 0x8c30c09181232b812300081ff055db6db6d802c02c66c38c0668718058340c000083c8640e166000411ff000560000040201043d887b60086432d82182182190c160bc646e3b7137171e20bc4d040c3ee0002c60021a080010408082000001a0461f62dc1300b08306a4104106421021024904032004204000800a2080000a21ae1ae7b2d6426c82e5fbe09611029000008240a0550410410231e8b40f780c260161060d001430c09c041005801104b2db6d808c1a1d5c1cc061300b0830680000881fbc06482c06882002080210434401c06482c0688219e60826954a0080020150000100802402401fb0301920b01a2091031282c0621a0862706400160861dfc32410401a55280200080540000402 := by decide +kernel
theorem a13 : Q 104 0xc32cc2cf20c625eff5043c28804d7e1b109bc1997128e144c32cc4ef0cf308e14401e203c40788d882407880f1d8e2e3d8e27155ec71777d8e3b1c2e24bc2e26e149740c0aa00000180009015005042cc0046db6032540577e8d510e8d59b8d6744ed3340030c813868262432061890b0c2858909bc3221624918508224a24a29124024a2b1289389c4e266b89255789c2e249c4c77124ded2482084082082092080a0aa204906c763b050400295027ee48e11bc35e60b14a6ad040c45e00a0f003208540001043e010a8200042a0000000b00b00b16e3438c02c1a09138000a4c9f8048c090f8019005005200008030db00001456485d90582e4663b5935905b26e541541205048141205080b815400a80c8005540000030cb00000816816a46ad46b2e364dc29055c010550550550000082550a805174aa0820820162462d0e3019a1c60160d := by decide +kernel
theorem a14 : Q 112 0x30c82c340b121efc0659c334c2c30a1679e2f0c8279eb8698b2370b3cf174bce940300bce95b104e71e69e463cfec54387bf0bb1c4ec6387e463a3120804129f0550414b828020aa0a40154140855548143b5476a8208301a3f60d035f49a1f3c1041c30570c1640938600aa3080a0082412402102890da24a28828a449048c9510421fede66a234e89a882d141a2680000000000089b01b00b3000133004037ef48f5b49b8a3f20c0c062870032086581330013fa080c0001660865800088204021034c40000107800204ee079c48c5b8d083030c4de0133865825f0095c204123f0010c32c01020041382cb00405621e21ed8878860864320704304310865b24f247c64633f6e26e2830080411f8801020cb3040820ed5a40ee9007fc0000806fde370cbd26e057d35e060005432c00010400430a8020002a092000710f13b6c086432d8244e410c10e660bc64733b7137105e283c4d := by decide +kernel
theorem a15 : Q 120 0x251191190586810249030c430b0c285890d3c09c82c340810c9449452201251589449c4e271335c4937bc4e171389c4c77124dec08001008100a40001021000208101b6662ccc090640820bfb16462da4da7920b1429c54180061890ce0c9389474100c3121978a3c6c433850b0c430cbc31211c28489289289231209049456271389263bf124c389271385c292abd097400010c0040580202d800090432c0022081a620000089c0010fd89182bf16e3420c0218c56e0100200004204004206988000021f00040d055e1c5c5b8d08300abc0c88c48671288c28819240c31239c30a262426f0c431ce185131208689289288449449c4a2492abc49242f89c493ae24955e270a4bb8927122bb8926f604000002082900004020400810082db3304883202048a2317d16d2426482c5418a15e00230019042a00133410c002150024002102aa40000000a9c7ec48c5b8d083 := by decide +kernel
theorem a16 : Q 128 0x92410409080a208124800281000900800b2082000021ae3ae04e1cd934575a37061c5822e245c48b488c26882c295517291dbac0613019cc0613019a037580f8603340458836276c489a0cb0c117496bc5b45b69876eb0184c06130184c06680dd603e180cd030c302e72196fe83045a2cb5f0c110f045a2f22f22f0da5576d8521bbb10f621badd7884c2673c4dc4278f0f1344cc6000542a015b84102094f81331330a80204010a82a80102b4cf2bb699e5411785981f712a7fba9c8c6feda99a10e83000000218000000000200026db6db0141e02cc0640218163020043026fde91eb5866e07fc59e06000542a012f84102094b80266150040800a82a80102b4cf2bb699e545078598b18953fdd4e4636f6d4cd2c7418180002a00410208002a008100150400815b6da67890025410c4a9fede66bced7984de60b07715b4cd := by decide +kernel
theorem a17 : Q 136 0x300008280083c8002800040008026186020afde00a0465d6c84e5399a6b2eb6427c9b2441441990415fbe4123b2492096402c820b20164a69658044101a4410173800014d62bac509f27334d15d729b24b0c3e0a60f057632d965fe43658b05904ecb160b0865bf28a43145359ac6613099ccd3466eb259a082082011c820165dccbfc023b0403002166080440403496b820103b039024aeb9427284cd36575a6c27c9a0619098618534e942c48c30a5529174e186218aee274d2e955db6dcbaf109f273c4dc4dc5d789a06079c00000c050001d8205042cc0079db618602574f9427284de66cb25eb3e1f26a2c6035838199410c4800105de1048b016080006373af04c7673c6e75ee1e3412f7000100a05c0977800080015860020100ec30c000cbad97584c27d339b26b3c364d := by decide +kernel
theorem a18 : Q 144 0x919ba490aa48ea0dad56ab542a14cbd242ad6250ead357351d5098fcb1d4ab8e8ae80110ce186063d02c48245a0e78618c9c681631f06e24238908e2423a12e848ba030180d10034406b1209c8a391c8e2713898ee463a06000820a2082ba0020f200142028400044084080d60fa5cce946100a2015975b213999ccd35975b3c3319a9242a90c1e248c5e66855172a28ac1e593382cdfbae6fc2613399a6f0f861b364922923a2082412534ca01110815280a0b2c0b209203488202f700002bac5098a13e4e669a2bae53648eca60820b0492490410494d2cb00880580d22080bbc0000a68aeb1427c9ccd34575ca6a49249065202a42249249048481249041040a8a2000025ebc75c09c399a68aeb46a4836924876815c98ba89249248152965c43b40a9103ca8a245d30770186c75c09c099a6e2dd68d := by decide +kernel
theorem a19 : Q 152 0x2492410242028820492080140800002002cb20800009439438fb87366d16d468186181b7bbf9b3e830c30c14b8d7c22d179dfc22ddfd1786d2cbb6c2bbfaef6da874369bafcece73bb6776ceed327370030d8135f0064583323b6db6184c2611174301baf80ce603b407680edc63f8d5c0042c3019dfc0d1040219174a0001a879d7f3ec0673d6eb75a0d01208618409041618c60103b1d8222cb6c96d2871d7e1ce0bfbced31da8d496a925da48d3d204348214d1d20a3a9249a49248208481249248e6120820a19ba4124054844876814124004150844942836b542a91248542a8ea85215448361b2512a3aa12498ea55c745740028170000a0410533f028805028a73c000a015932f1318c0a19028640a232db085740608c5802840513193e134a05d28140a058e8145857 := by decide +kernel
theorem a20 : Q 160 0x248a98cb3c788332082befc824524825900b2082c80590410402c85d20c101b7800015bbc5a18afb82739db68b6c364659dfc3b7829d7c164b0582c14e5e3bfb2ee7058efe6cf28b28a2b77b77ecdf6fce73b6d7e7b4cfcd030c84c30c30d2858518614b2c245a2c11869455de274cb4b2edb631d0cc6fb9d9ccc76ceed31db29b243a71808c9cf8024000028020a600008b611080002baf8b4314e76dacdb0cde3ec0c33230159397c30a4614664618026be30c0c786db2acecc8bb322ba4d0f139db6936936b265ec9c7a4fb4ea5da42a9225aeab542a14e3d450eab55a8b7b4ec6da766adb69ab9a88d5e588d828859c38c06aff033282c00041bb841001685d28003377ea1e7dc2ce7add6eb41a09bf8c292f2e0080604ddc3200100000040201db61800199e76686ebefb73739b36b3698cd := by decide +kernel
theorem a21 : Q 168 0x4a25c320b0c34a39128970c2b3990b0d28e734c4b8531ecc255dcd312e318941e4201d208d28c70b91d2c7762a1db4ba77a5d2a49242a923a9edd2d7548542a9ab6d2156b14d5b6d358b535509efcb2f6a184b15d4fbe92154879f124fbe2a1543a74aa827511c3cb1415fbe86fdefb83f39db6db69a79a06000820a2082cc78180005080a106442c1104e10827080d5ffa5cce946100a20159a1b2fb599cedb59b59b45352485521d7c490a8550e7d2aa09d455ff2c5057efa1bf7bee0fce76db6da68e6c92452498f120824104104405825880b2016412245d20c101bf800016862baf8a7af8b39db68b6c364931f2990f3e0820b04924a641041208201622e906080ddc0000adde2b778afbc59cedb45b61a06000105030000503207608800a00130c301057df0006686cbafca73b6d66d66d14d := by decide +kernel
theorem a22 : Q 176 0x20904620920819100a0510519851d104900019020a7de1400400282054c0048840b6122122100a0502891d123a208209200001020a08243f7820000829f78520819100a2082b6c28ed300102102d84884884028140a247449a8020920d04004082820900000810814820240a0502882ba14769a40102122d80b10140a201448e891d49275d48552474669242a154d77705ea148551475d2512a06d424922aad422ba2ba92496a925d84901521240a3a927b749249209042049249275f09041051ffd209202a42243b40a0920020a842064320619918502b2fbcc81700430ce2433890ce1491988cb6f120564e3c06326c6644cc8170019f38c2831e6418f0c8e670b99c88adbccb3b3ccb39964dcc8643205233226186240a250cd2cb0ce6492584ceb890ce240ac9b4d399130c332110180c1147389a5a7851c8e66263b996767b667139964dccedb0030c367decebe03c03d8067cf800c51a601bff8c680f00f00f0018a34c0375f18d5c060cc30db6db6db10f0984c261363763df := by decide +kernel
theorem a23 : Q 184 0x1080581c30c068820422e9400002d43cfbd680ce7add6eb41a00002206240c481a00860320f8406c8000689e39e75f0184f38f1cf1cc1a002109c000041f406417070c30c052300000800308f1f380c279c7a53f2078c100001905c20105822e943000000201611e7ffd680c279c7b27901c1a052902080010410c2090281c0a412458ed5041023068345a030980582983ff002219c30c0c7a0589048b41cf0c32078d02c80e0fff1211c48471211d0974245d0180c068801a20358904ec8a385472391c8a389c4e463b898e8208208040201008042a0a008040209050241401a4145a2e9040015e3a355aa7fd1ad3b65b428e850b620904720819100a0502891059080908414485b09432000320410414fdc2a60000816c24122000a05104 := by decide +kernel
theorem a24 : Q 192 0x249249065202a42249209048481208208443b40a0800009439438fb873b6d16d46a48369248ae8208544f4124924104240924104141da0504004008ebf0470e702635ee314e68d924929904120914924447104104150be212c805900b222e9060910427020e44105118afbc584c67dc628ac0c00028020a88e002300201591d82200280320fe180b8002331364e7284c65dc6c9cd9398a6800502e0001408cea2014402814539e0000a015902b2ffe263181432050c814465b610ae80c118b005080a2694fc05d28174a24028140b1d02cd5249243f41042a1ba482084812082412487681412a000047ff82396c098c7b8c515a717030000a0082a178180028020144147608800a003905f0c30028a00b036c88d9b65098c3b8d915b2ffe2fb248208208209209208208248222d1629060000b78e29a29bccffb4ed16d16d := by decide +kernel
theorem a25 : Q 200 0xc30c02cc680200018207658000635ef73ed1613d23deef41a00c11600c8b0661b6db6c48182c230fd01bec061301c8c07e80fdc6e34004205118603441008219174a000006f73ffe7d80c27a47bdde8352499159162e532290c589931dccc7132636598cfbe92c26db9192df7efba9a061860b3d0618618618228a248449470d89db4dd3f5cddf6884d191a376e8fb89a92492082120492492457090410510fd209202a42243b40a0920020a842411c7dc92f1bf718a2b4924820848124924913c20820a21ba4124054844876814124004150848238fb8131b7718be31201048000051020a082475f82000082bff84149040c88051048db0a3b4c0040848a3bb091099a62014402c7448e8935 := by decide +kernel
theorem a26 : Q 208 0x2cc38b81861820f40b1211dc7a221f2231c88c7628fa31d116d858c38618681646f08ce030180f1003c406b6209da5970b2e2763b1c76389c517f6335c4c764562b0582c560b0582c65aa2cb9c16578f94594d713d7dd427a9bb3b425c5606000000a10070000219202000200076c4ecce00926278fa43a1921324164e4c945f02918618614d38618608b45ea75263986ccb3b32c96f6d89f4c613c5c8c99193eb26b26818641618618614c65b0b0a631861283c843ba411861713a6276cb6c63f4c6fb7984cc66bce4663f6535241b49240a51249249205289255289205449245ab4a04157debd4ffe9f68272391c15e19664bcb80200b3c02cc0020133000040201db61800267eccfd59bedcdc26b391acfd34d4824820a84051020900801408020004005964100000bd5ec7dc09ace462fa8d := by decide +kernel
theorem a27 : Q 216 0x61a538c06b17032cc0430092e0040040ecb0000dee787cfb6184f02f14f38b834049f0310c00050024b800338104000007000000a62261d7f04c02c20c0040000c0501208018204008200000d62263d103f8260160a611dc004201058618603441008ba50000dee7def40613d23deef41a0021028b031206240d1043608045d2800001b479f79d7c0613d9bc53d10e0d030c3048f2521f418618618608fe8a38908928e1b124edb0a486f124e989f7d3e775f44268c8d1f51f7134108000058609174a1800000480805a27bdcebe0309e05e29e46f0682064810300423fa58000209040a40a458ed50410231e831f06ae03098058298467 := by decide +kernel
theorem a28 : Q 224 0x49534df89af054cf82c960b0582c4af249260b0948724524517df5f6fb72709c8e46e4fe92cd030c84c30c30c82c30c11242451046189143789cb1389276c2ec63f4c6fb44268c8d191a3eca6818600000404602800564763b0080051b0c300281433a36621e509bce21d9887645629a208041800204204209221e41332c40c8820adb0a43000a0020a20a98e153480204205b6904cd3028144028935123a06180000186005028020a3b1d80400361a5430028af6e0331367d9426f33594c764562da082082010a82802010790402202802802011257b7050928201a650522c774822024096272fb29cda61394d699b28ad24925524bf40a8a25ba49240a8924aa51240a89248b5694082bd423466e9f6826e2ee2f057248208241144afa608148148209040a445d20a82408fe0017d14cbc538fe42723918a2b17d := by decide +kernel
theorem a29 : Q 232 0x41008a00001208108248206440c8820adb0a4300000828815300102102d80b109a5028144028935123a208040001051051021049040c88233e8820adb0a06e0000102102a608040840b602c426940a288058e8903624742126ae0100020028514409080a201440a0020022db41024f800082fa2fa2baf98c2723918bec3449ab106913bc0020a04160d000208008008b6d044125c0000be8af0e2becc613717058a2b86a41241054202841049008008080208200259641000013d9ec7dc09c8e462fa8d4924814a249249205289255205440a91248b56940828d6b46a21d3afa09c43e6e0ac0c00020a06000000107608800a00130c301050d880502c67d65d7e509c8e46cfacfa29b105a54d39c20a8820a1b102124104a20144105100a20020022db410247800017d17d15f66309c8e462fb0d := by decide +kernel
theorem a30 : Q 240 0x1861861ba630c30c30451451c31236d89276245d8915d80ff71a1a2eb4416888c934911810000001050000001048c000122d86005f45a18aeb4416894e1b0460481010040250000081014c1c8102106c058840281401048e8b1316862baff60b64a62c4e1ac0170000404c00000007608800a00a327be186028159f59a1caebfd82d97af64a629ac0c30c9ee30a1618618681608a29124024a2b1236276589c2e2769a44fdc6868bad1fda25347f649ad248552277c41b485514497fd34635106d29e592c15df5f6fb77d91c8fdf43668180020828820bab0300040840808c30418c2063080d62fa5cb3c48c2014202b3eb2fb2184e472367d67d14d492154899f1242a8a24b7e9a31a8ac5e592c15df5f6fb74272391fbe86cd := by decide +kernel
theorem a31 : Q 248 0x8c008060190008001d82200280327fe18600502815911b31395d7fb9476446cc4c5340c34a161461861905861853530986c30461a5143789c2e5a5976db18fd31d0ddfdd66350777f0598eafe536098000480320000214c002010d8410002814462c4c575fec16c94e1ae68c1180a00195180140640642aa80400361860006626ce8e574f65ddfb3fb672629a0008041618603441610ba50000deea1e89c2dd78178478460d440c48189034416000193fc2d8261d28000611ed1e89a2dd78178478460d013ff0c304ae1861861830d879cdc30d96c3c36965db615cdc37ba7aa7b477ff4474377f75bbf82ddfca6efe23359bb60060301d8336196db6e9e0305841dc4c77431dbac760b1d88c7623c6bd13 := by decide +kernel
theorem a32 : Q 256 0x1007643000004300201611e35ea180c278178a794bc1a31023088272209c882722192649f4446611223030c329b8d02ca5e19c30c340b120868a28921125158904ec49385271389c49389269ff138986bc4c740c000040c8159070000008600008040db60ce0096402606c911bd3fa43b4909920b269fd92980800000124800000820020024b2c8244810473d96c09920b17268d8348a4e0010510551f124020010100020006da6960000a2316fbc5a1f213fd82c50071726104804000020924804020100100125969504900205441208e1ae50e04c75c1628ae04f8120100020a028a2f24000010020026d9412050f000b1317d1687c84c73c162bb78a530300480a800508207000050f0204000400815b1389d89c4804824424466bf51b49099238e4e4c9067 := by decide +kernel
theorem a33 : Q 264 0x2e0000a0180000000ec1100140026186020a1b028a0502b3eb34395d7fb05b324ec94c53440a20b4a9aab840910414362082c9000001020040040b6d048829f81072209145c5118be8b4331bac79c162bd7c340a050281718c0a19028159298144646620ae5e00b80002805640a260000204051186083180284051314f0174a05d28900a0514a60514d6058ea4920904224924104101504121da05048000410470d70fde04c77c1628ad44380186a9e301a41c0c480860000005b2000002c23cf0fa86c375e05e11e118342a38c3324bcb8020649070000000a00040206db067000424a713f4874325d6482c992764d082482482048405102890000002002000cb209001010411cf650e3ac9058a53468006186014fc6800000030c000020086000b7ba86c375e05e29e537 := by decide +kernel
theorem a34 : Q 272 0x1800000afe4357708020ab78000242000201036043d88780e79139043094dc478fa81f6e3c3c417894f135256748362a1540da4855145d3463512a7cb10a2a93bbe88e86ecf7fec16232986cd005c00028405080c0010210201860831840c6101a41f4b89d28c05028aa3e05028acfacd0c86ebfd82d911b22314d4957d2150aa24855145d346351483cb10a2a8fbbe88e86ebaff60b1194c366c9000004050a2884a10144028805090020006da0902a3800082fa288c5a198dd7fb058a2386841241241024202841249000001008200259641200054090473d9438ebfd82c529a344104124103220140a20a330a3ef8124000020a20500100105102a600204205b091091080502814486b123a927524924959d0410aabe82892082092080a820876814100001268e08e08e3aff60b14a68d := by decide +kernel
theorem a35 : Q 280 0x10460bbf8610de0d34ae38040201008348a400175d73c8690e84e6ce432df2190390d5de90571d020804760c09fe16fc20fd25ae07fc2db856f0300001007370630415b70000110c32480010081b621e043c2021840865329e3eca7db884f171e253c4d040cb5e0002c6008b74100085970120400920000000169c08c38b8b770c02c14c1a0acf8000a4c9f8010159c0acb80190004290000401b6d800024c94d992741fa63b59e1b20b64d4824820a84140a240000008001001441000008d4235eab504d905cc9e14a58029028240000209048b1daa083010410231e8b42c780f860160a60d0010861813b0242080580042b7a412db6d36c046161c44383980f860160a60d := by decide +kernel
theorem a36 : Q 288 0x17fc0080000000401d90c09000003202022df08f7b9bbd866e05e29e5a706804104c6000102151c24f860f04dfc17b82270b3e0e3182181c1041069042ff85f7092e09bb82ef043e165c05f7c01200100159070000019000040206db02732012196492994fd21cf392eb2485c929b26809008014080249000001040040041659048900204882411cf650e1ac9058a534682100000860104322e943000000201689ef75a0309e71e94fcb1e0d182000032df8408c1021174a180001200640402c23cfbc730184f02f14f2c38341042f7a0410411861900690bce14fc247826de0b9c107857f := by decide +kernel
theorem a37 : Q 296 0x9243b4815121da05440a9144c31dd2815c70631fc637888ef1e5fe47e24f033c0c00028020ac6e06019000804147608800a00396ff0c300281456446c9ce5099b9b6456ce8c5340800000082900100020400800516da09891201cc08482a838b2316dc4dc4162f8e5340800000a14900000484140100036120904000410a5317d16de42683718a5314d924104120162a60822105100b040a22e9059704816dc001216262e8c539f2139afcd8a2b14d005c300000372300280c81051d8ec0200076189180a2b1780cc4d98879426f335961f645629a02480000010010014627080405012db288009013f7187e443c92f79b8c5a2714d0086070820400820000153c2538387cc2e08bc06385af := by decide +kernel
theorem a38 : Q 304 0x400000502892000102002080c824120040205249e7b2d8eb28f058a5314d490482422092490482082510400017bc455789cf0f1e569f28714f81de20920825100a20828814920000020400800416da098981b0bce020d2e10905118be8adde633593bc038a5386a48241a1d04924824104128820000bbe2337c4df877f2b4793789fc0e719a1d000850200010de033384d7076f8c3c133867f01be90412092410410510400021bc465f899f0ebe530725f1378cee209209a54d9bc40cce2082b2f8924000004080100102db41310e16c2eb81032b882451717d15bbcc66b24f80717c7231fcb0582c164b0582c1639bb2cc70565b97b9bae7ca2b278a2b23eefd11b77eecd648f00fbb299acd := by decide +kernel
theorem a39 : Q 312 0x241068001049201000028008009b6826817fc00208288c5f456ef319a682c5f1c360d236380041408249008000208008001b68340bee00120a2315e1c56ef31bacabe01c515c3420900800808124900000104104004965904890020b30848239eca1cbd72a78ef15ebd1a924815124954815102a44942d5a5020a5674d5e915d35f94f8afc02749240a8924aa05440a91250b5694082957d353a44f462e52e2af1add249208212249241041241015041243b40a0920000829a38fb8ebf0d3416294d1a924926af41042b53a0924820848124101504921da0504a800011f70470e7026682c515a341041c30572130c0938610140143004424140905005125125125144110120904311b4df689cd109a26a26a22b := by decide +kernel
theorem a40 : Q 320 0x4fde921548d9f124d7f3342a81b5ca8a2617964ce0b37f3df37fec979ccd360de0dc36681000008140850a48000204204008204105b696213122c6391010c24288c5f45b4c7c32cf718a5314d0200001028cee10a1ee149000040840801040820b6d2c4265458c722080f14462fa2da63e1963b8d24955126df4935baaa28955124b3562b203c36530dfbe3b437c341b8db5cd030004080400208020402000102101032cf13b6c0860903a62369fad339b4c26d335a6688b8ac08001000820a40001008100200145b66609890c80812288c5f45b49e1931de2e4c53409201000200850a48000021050040020b6d048830780872108288c5f453d73184cafe01c515c3524104824904820828820000c0e2363c4ef879f2b6795b8b3c107 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (s a16)) (A (s a17) (A (s a18) (s a19)))))) (A (A (A (A (s a20) (s a21)) (A (s a22) (A (s a23) (s a24)))) (A (A (s a25) (s a26)) (A (s a27) (A (s a28) (s a29))))) (A (A (A (s a30) (s a31)) (A (s a32) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (s a38) (A (s a39) (s a40)))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk B p10u3d2 p10u3d3 328 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem a0 : Q 0 0x8b6926a141b64b68371d45b4926545036ea5ca8a26545132cc6606d97561ee94c57ebb6eadd68371ba6a49285019d55124a18555144aa8a149585431d4b474ead9ced58ac02394ca67bf4f769ec567b75a0dc601f3506d06d202fa4aa89256150ced56a18ea85430ab0a8a2855500ae929dab15803f2994cf62b3d8acf6733dbad06e300b9a836926924aa89250a8558543217566ea149549b855712aa24936ac5626ca6533d94cf62b3dda7b75b0fdc600f36490982c15d82bb03724b0592174982c160aec84924574915d26115d245749558cca76b158cedb5bad06e319801c662b92421c21c15d81b164805765c460aec84588a28bae8b114457518454514457512d8cca62bf4676e0dd783718cfc633348604f25924924b6496c92496408e03fc59254de9b8494d929b25146146145125125564c24924924aadd2994c57e8aed51bad468351b8d46692c06edb7496e8cc05e33c9ba2b19809dd3403e017523ead4600fb58addf58cc00eaa7f592c96336d8ce964b158cfb64b5f7a8d46a3a5a8eb633a5a8eb6a32992d58e33a5a8cd := by decide +kernel
theorem a1 : Q 8 0x5dd8aa77145318ac8ac94c515b210f14d64662841c5f45d198d8be2dad95338ab5f66d6b57f450ddad7aecdad5afa314376b5eb98c564566d629ed9958a7b641fe283dd4bf7321dac53db36bb99ed9b58aa352f94cc6a4766d6a5f3595198c1decdadd5ebb233b58ad919babd766d76b0738a28a33177788ac8ac8cc5759198aeb23315d16d14e663159159158aeb23314f6c837c506be2a87154cecaac519b23355afbc53d8cc56c8cd56bff14f6335e3ac9f169b62f8bab233c5eacaa1c551e393c496c8cf1067b233c496c8cc674b6466335e3b23319831d9198ce97882fd12512518d92e345064a0d105b926a2332415e0a704fa97c94546a9f71a97c12e4b0fd1047aa7d87ea5f04392c57471c55ae9b533a2a3c5068fcf15abe2334db6d151a2a345468a8d151a2a345468a8d151a8dc68a8d46c074546a3603a2a3519a8a8d46834466a3a5a23351d2d151a8c0fea141b5526a5703ba0dacd5ee927126eacdd24d4293495512037a480beaa8628955124b3562b009e1b2986ca61b158aed0dbad06e301b9a920d86c95124928542bbe5aaa28895124496d431d51b4ea2d924c2613a94c57eeb6ea53d5d78371b6cd50a0dab0a0db31b41b8ea0da48361b54b6a2492554512a94af124cab158cba2b74a7afae8af575a0dc6e9aa14934bb41b26368371d45b49255323357bc492aa28895124493098486d061b2986fdbdda1b75dedc602f352037a4b542c81b75248542baa3aa148542a8ea84942baa3aa11498e92ab1994c57e8ced6dbad06e319809c6653 := by decide +kernel
theorem a2 : Q 16 0x49249241041220a2a4990132082bb1484415d8a4324120820a17f8848a42201609105100e905e71094aa029e391004bc5118a1a7174629cee6eb04fb8c41008000040820a49362208292c290882ba148640041440840801040820b6c9b884ca84d8e4409b14462867c55af8b6aa7dd6a9f71c924b0582bb032e4b0c78a1879205fe582c15d90cb058292e422cc71149721149788aeca17714978c86158788ed7e8aedb5bac12ee3b58aed66c92130582bb057606e4960b052dc84982c160aec84924925c15d2612428e48ae92ab90c23311daf4633b6d613047b8c662b199a922da0da4aa89250a85255451230a8518da8642ea2a290a85146428c4497933dfa4b159ec564b75a0dc64b348616f25924924925d642ce4b215f0ab853f16494d92ea6e12428e9b25145125d46125124925564c24aac925d25564aad56531194fdc9daa375a8dc6a329a8cd2184fc96492492d925b24925909b84bf1649537a6e125378b24a28c28c28a24a24aac984924924955aac955925b3588cdf419f6a8c26a335466a8c562dac5118ac5f14668dac519a2b57155ce88cd6ae5315d19ac3d119ad5da0e2ba33118a298c54456561e2ba88cc50db212715d4456454466292d1198a4b4466292d14515438baa23347544662a8d129a24b446689ad108fa24b446633587a2331994d1198ccd688cc66117 := by decide +kernel
theorem a3 : Q 24 0x86207259249259259275643fe1f70f7e2ce2ce2ce2a6f66125125145127546124924925564c24aad560b0582e46e3b5466a8dc6a335466c8269530f38809104143be140d882ba1449892000010281bf0850db85240200204204008204105b6962132a02de391004fc50eb8a23154ee2da637582fdc6209209891041496140d882ba142d8100020a20420520000810810020810416d89884c482412202450e78aae717d16d25d64b8e490982c146703724b0582bb1262bb0982c15d908b0924576422ba48ae92ab14981b0d8cca653f4676ecdd683718cf263335071d06d42836c86d56cb741b6636837036ea41bf4992da8a06d06d2e545132a28996633036cba2b7561e2bf5db756eb41b8dd3520dba4b542c83381b492150a18751d50a42a15475424a2576a3aa12498e92ab81b0d8cda0e10ff4676b6c260b7058cc563335a2da49a8506d92da0dc7516e06dd4926545036836972a28995144cb2ca642becba6ba2337d76dd584cd71ba2b9249241041220a29208209109108241220a212c8059041497142d842bb14d980e905e71094aa02ae391004dc5118be8b68a1af5d7bac14ee3 := by decide +kernel
theorem a4 : Q 32 0x65897c52db308aa8f6551eab7bf8a5b65562f2cc6cb12bb22b3bb159547eed91596b3598ab317915931b263e596cb2cb2cb2a8f2dad9cb60b05c8cb76b03cdddb8cd35584549ab08bcb554ae296d91278bcb555545554ae2b22b2330daaaaa2acc594555564c6996cb2cb2cb21b62786c161b91b8ed0d9ae371b03cd5555555615448eaaacb65a5558615559dabcaaaaacb55083d556156165ab5d58dad55bdced579aa1f79d82c167b919eed3db8cf66b8dc669aaa4d549aaa88fd55555596b34aab0ab0ced56ac2f311bab0ab0c2ac2acec42eaf2aaaab2d54ac33b55e6a87be760b059ec167bcd9edc67b35c6e334d59acd52eb35990d6622f59e2ab59889d5ae21f99ace773b10be29b4dc24bc536b34de2b3c55af3b86673bc55af8e2ad7c61c71c7156be2a6fc5560b05ae9e46e3b574e6b4fdc6d3f719a6cb2f3cd4e599f263965d6549f3ce32e32cb0ead3e71e717ccbaf3092d66f8e38e32eb8c38e32a9bf15582c176b7ffb8edb59ae371a91cd5239aaaaaeed5547a2aaa490cc68c6ac2ac2aaaaaab357955185185125a30a28a2eba8a28c28a28a28ecc167b919edc67b719ecd533b8cd35249221f28a9aa49a107a4a66b16a6aa149145177545228c0da851466a8aac960b05c8c96e36d9aa6f71fccdd4d := by decide +kernel
theorem a5 : Q 40 0x10c6be4b24924b23572776c8d3c96468e33fc59c466ec92ab4dc38b24a24a24aad185144955924aac98492495592ab2556ab0582c172371daa33546e35182d46690c65e4b24924924b24bac8c9c63e317c5925378b3892d98494514494497518492492495593092ab2556496d566b119be8a5ed5184d460b51a0d466e2a47a9fed160f93fb47e64c6d1d7e7db2436aff627a3fb2590e8bac5f5ff921b57f9ac61e307577928abfea60b17f937317b92c0fb98bbc9607a38e3aa6f5471c4669bd51f9e22e7455fe8ea8a28abfd1d5157fa2a344168ded157fbac4f46f7af2d135a23344d445be8fcdd35157fbab774d8b5d37f321adff1471d5157fe243c46643167e22c746f6bdfb57be2bf5efa97f1f9af7cf62b721aebc55e433daebc54ebdf371f9bcfe78ebf3b537afcfb78a99d3743c466c5f14fa6f5f9f6de7f379eab274de2fe6f3d717f34da8f171e383c7e64bede383d4dc452f88cf151e383c7e633ede3f3198a3d585549aa9352b8a1d52dacd2627f13baa5b944deaa4d58526aaaaaab365895d2aaaa23f5558566acaaaaaacd54aacd5955103acc360b0d82c360b71da1b35c6e334d5555756932492594aaaa930ab0def96aaaa9757954944945224ded184955a31b5aa37b249249249d4160b91eb6ea0bd4d8db8f066ab08a9356114b6caac5547b3ab1796aaaaead26aeec564542aaaaaaacc5e5555552b98d54ab2ab2ab2ceac4f2d82f591eae3d4dddb8cd3486b32592596551fbb25965b2d66cacc45ec92ab59a4e66c924324864aac87090d964abdc927564c24924924ea4899ef60b05c8f676decd8db8e360b34d := by decide +kernel
theorem a6 : Q 48 0x410410490478e010a82a804205038e2010d305500880a00854155a708042798d9c14310510aa3082aa6f66310510b1d4148c6c06d301aa030696980d5034713b031f1061ffb5efc8d7bf6af7c77ebdf3414e83cce6410476e0e182b95182c8064e6434c955e5718413990d34475f9330838e21a7834c1540e3f080a00855a637705500840a69c2036980d501834b4c06a819f89d818b88307fdaf7cd5ef9abdf15faf7cd04fa0d549aa9355555555565b2d2aac2ac2ac2ac29b855aeb3756196125aaaaaaa6d59615615554daa954dab2aa9b4d82c167b059ec167bb4f66b8dc6c3f340030cb30b3c3a7189039fc472f851001c7e1b109b0ccb85130cb313bc36211c28803c407880f11b10480f101e3b1c466fb1c4e2abd8e2387d8e17125e17125e149558bfff6a5f918aded52f9aa5f04ba97c6ff249d39d382c15d8939254d8b0a6e11634e34e0b05d642a6f59be38e305d7187195370c2292c5745ef135239a2afb548e1352382c10e2b5d39aaaa8aaa928c2aa95c86634555551bbaaaa30ab0acd579aa8a28a29768c28aad185145145155a31b461851475fd9b23d6dd4df9b8d5aee3c19a00218670002a090020834c3208200442a0081624221126f6114610892ab0918402110510292202b2391c8ec8e44221108898fed7bf23c46de9ba1e26e28349248868591d41b436749228553550a4296d186445145475428a28c30c7457467fb36463314fb6cdf982c6653d4d := by decide +kernel
theorem a7 : Q 56 0x249d4bb4859244b55aa48a15448ded3b1d4ea29175d8914623057466eb9584c66139584cd3466eb259a4322792c92492c911c975921f92c90dc85e4a6f1213b24ba9bd494da2892892ea3a928924b25924924aac974955badd6130984ce6a33546eb51f0d46682d30ce99f4c83e091332581e1599a4c4cc82e40f0c899bcc80e1329309b99e000542a00f7c20810476e026c4cc2a0081001505500205699e576d33ca81af8598197895336a7fba99a2d7b6a6682fd061a619c4824324dec0a4a4c12190c937b0890d8009248240540a004103800630a8020401642a0aa0040acce576cce5432190c8848ffc9fdbce46435bf926928356155264dec549937b14b64aac5dd92330daaa922aa2b2292331526aaaa8ab316514924925124924924921b0586d89e1b91abfed0d9ae371decd000c312190c93a08061890cbc3a7189133c2858621865e18908e14244944944918904824a2b1389c493bbc492abc4e17425dc2923f747f66c8f1b5135141a23ef03e70ce2433992556090c937b0293bb0c92ab0890d803dfc012032050c922040e00321960081000c60b2c0101599cced99cc86591ab864322321b247ae4b21cd9190ed24d2506a149350a0daaa5741b6466ec1e7a0da492aa574c8cd24e24955144aa8926596532c86cd61b3586e462cfb437c360782c15ef57 := by decide +kernel
theorem a8 : Q 64 0x16a97697683628ce3b1d4b4f4926466bb16449328551124c911249248a2eacdd5bada3e1357f9cf566badd61b36490914525eec592131923fc15d8b4f1610e1305763a2c24915d2556292292e8ae925b19bac2613199ccd3556eb19badb66c24fc759d62ed9bdc745547bab778ec8497660b0525eec58a8f65cacb2c582c31b2c582c6488ec8ac8a296dd65b7584c265b399a6eedd7ab352496a891fca8cb896bab4d62d45cad628b92dad9c19a763ab521bb2e34e62dd6eb9584e56739584cd35d6eb3d9a8369769121d2e5496269aad6a6319ad63ab55aead358b233a8b5e48aea28885ecb8d386375bae56139584e561334d75bacf66a0da5da4972a32e25aad537a8cdc9eb58ead524deaab4da8b951449b4dc4dc4dbadd72b365613959cd54e6badd67b34514c62b22b247f15974523b8cc8dec8b8bc5919f14d8ba8cd915678b64564678bd59171213e2cbb8917d9c596466cbac8cdd6eb62b84c267334d62bbad8ae13b59bcf28f2adf25119f21b2198d1e79e48ae8f2896f9d567ca3ca3a96d1451451451451751d5a2ea2ab45125bac261325aeffe6692d91ead775e0cd := by decide +kernel
theorem a9 : Q 72 0x90a4f2330514582bb151f1b7198c947e4d5b6f384382c14b73527798c584df15d908ac8a5b676743a1b4dd57ed3739db6db6cac97f2b28ba0da5da490aa4896aa11615a8ab4750a42a154d5b6d358b51139e59aa82d0e872b55fcadf72b39db6db69ecd21943c924924964a0e4bac93fc926778933b9d93dd925d9dc24ef273a28a31b4518da3aa28931b84924924974976874355fbed4ce73533daa67b54cf692dcd4924bb41b2512cc492856a4a31a84df4896d3a8a28a8898da849249d5d2496dd0d57efb6d9cdb629ff9daa87b7537526beb6baa4fd5d19dec66e8cc99ee9a7bb4f6733d9ef067b263bb2b25f9ecdd7b7af6c676ebdb19affcf743c1eac5fd5b7dbd6b64b7258cfb7a9a33a58cd78eb54bb99b03d2ec55a792bc94e9d8b4f756ee969eb55a7a42a9092f12448799a15419ae5451113e593382b47cd68fbada3e13099ccd35d6eb0d9a920d86c95198925aad576b772518d448a8a22466896e3a8bb1d4e924c2612db7584c26db39b6dd7f33550eebd4d5aa5db37b41b14669771d41b4906c36ca9220da57342a8b95147532cc660ae84dd75b6c26e84cd3776ebd4d := by decide +kernel
theorem a10 : Q 80 0x259facfcade836aac5d2ec559f959cabe9771b6976a159fa42a90a9f12508a8550a4e954b8751143e58a0ab4f527ad3e86b4f7dae7ce76db6da4d73542976af68362c6e6ae3a836924ac2bb164490a85511249322249150a2aee86bba1ad3df6aff39abfedb6dbd9b24848a292f762c9098c951e0aec59f8b15bf0865b82bb1d161248ae9308a48a48ae925b19d0d57efb199cedb55768ced199b0aaf176cb547c6d71f036cdee6ac52dc0dc854f6757058292f762c960b0582c54bb2cc7058c941d91591452da93cb74355fbef7673b6ddddae9b246dc260a2c75d9098cc160aec85e70870582bb1d249160aec845245749dd8ce86d377d8cce76daabb4664cf19d0d6a976976836296d06e46d06d248552475d48542a88944a88364931415d527bb4355fbedd39abfeddddae9a8369769242a92250a8458568eccf50c6dad52561845512aa76a29dcb141687433daafcf6fb959cd83f6db69ecd145318ac8ac951c565d14a7eb4729bb2298c564516149b251f16773b4dad1c56568e2eac8b3b27b98d974c652f64c6cb2c96d9d9d0e86c3f55fafdce76dabf7b57ef6931cd := by decide +kernel
theorem a11 : Q 88 0x9185d24855247506d6ab55aa150a60f490ab58943ab4d5cd475425e7963a9571d15d2df88e56b5f95db2b098a9dc60df159ecd41b49349255449286156150c55a8612d42a150aaa289550c0e929daaf345dfe4d6233d9a7b34f769ec26682c1ae2b14524524524b6286c91491791491492d8b0b22b22981d14492da3aa22a2292492e931b25d27564c6d764924ba1963df64b5dffced25daabb4666a49d4bb4859244b550a42a1544b54ea37b4ec74b68a47551228c463a2ba3389cadf633b65613a1b8c662b3d9a004433861818f40b120905ff05f7c30c5ef1a058bce0bbf8908e24238908e84ba122e80c06034400d101ac4827228e472389c4e263b918ee2232c3bed64e13c5c78e4f12ebaaaa2aaa4aa5b243643265e552e7aaaaaac2ac28ab2aa8a28bb1b46368c29146368c28a28a28ba8c28a3a88cd7deb6ea13d4dc19a4b15c95c11c19cae871d19c4e4ae0cd9553c5db8ac57146628cd8ae238e8ccd72870b8f233198296fe1ac52dbc7636e36d925c198a33833146633527cd4674379c4dc15b735146735c7114673514b5f351466c8cd919b233146633358a3319969e2e7e3ee2afe36e4660a28b2b868a33859f92b95bee4ae56abf92b92b6583f256c965e4ac595b4dd6bf0f72b364ae4ad92c7c958ac3f92b1656d3755fc3dcaca2ebdf8dcf82cae1ec595cd4b0e6316570d1656632bf8b2b65a5e2cad9198b2b959a2cae56577 := by decide +kernel
theorem a12 : Q 96 0x125aa49769232ba40869042993d20a3a9249a49248208481249248c6e120820a185d209202a42243b40a0920020a8424323c11c7dc098b5dc628ad24855247506d3ab5756ee90a855125dad452dcbdc763a8361b4522a24518a0a33a1aafdf633b5b673f9da33b75356a976b541b66f68362c6d2ee06dd492ed0aa481b41b48542a8ba68c6a20db2cc5057686ec4db6fb7426b7f71eec56e9a928506d6a85522490a8551d50a42a8906c364a25475424931d4ab8e8ae8cc472bf4676b6c262c7058cc57a9ad42926836bb26368371d41b4ea0da4836836aa89249551444a52bc49124928925d35d359afb776d5d84ef66ba2b493a8c7e90aa4892150aa36d42b55a8a5b50c6da7543ab4d62d445ff9622e7c16874395bee576cace76db6da7b3506d2ed231ba42a9225aa85a70ad458da866adb5aa150a6275355ab4d18d445f7966aa0a5c789cace72b55fcac262bf719cce67b340028170000a041053178144028145313e000500ac983c4c63028640a190288cb6c215d018231600a10144c5efc26940ba5028140b1d028abb76446c965db9e1315bb8d915b261f := by decide +kernel
theorem a13 : Q 104 0xb54bb5aa0d8b0a0dc543c547a49768552475d4855144697e9a31a8a133fcb2582ba6b77d7dbedd09c8e47efa1b345155155155845547b22a15555586164564d4e2aaaab0ab0acc56559dced34d96d98d51eb56766cb21bf551efb54784d83f23547c8d5efe9a6a547a5da490b24896aa159c2b58ead52150baa4e269a31eaa259cb258296fd95e8e56fb9584e4723ddfa7b364919828a2c15d81b919353c164d5b6f389b82c15d9099dcc6298c5d4c669f15915d6637efad377db4dc272391fbecacd959a951e9769242a92234bad5422c2b58db5aa42ad629ab6da6b16a6a8cdf2c966a2fbecad6bf2b7dcac272391fbe9ecd59acd52e4aa5d66a97599a3d52fbb599a1fa667f9de33b59a2b345b6b384cee66f45146368a31b46145146370a28a28997d17516dfbebedf6a6709a99e46a67f54cfe9a6cb2ac7c9a9aec90dac7e531ca6395a7298f67a999e5d5a72a3298e544b68c28a28a28a28aa1d18da28a3aea8a3efafb7dfcc27f337e723f7d5d39a28a63159159498aa8f67762b2298c564565b62ea88ac8a8a28c6c5851dd8a88a8c6d18da265f4514512dbaa6ff55eefb56b84e472356be8d5afedacd := by decide +kernel
theorem a14 : Q 112 0x2cc1bfc0c30c0defa058906ef06e706dfc88c72231d8a26d718e88b6c2c75c30c340b1b3c1b1c060301e2007880d6c413a59713b1d8e271357e266bb19a9ae2658755fa97c26a5f05a97ca6a5f35ff3cf3caa5f99996f92daa5f9979e79c5372aae372c6d370cbcb4f99576f09adf98677ccbce24bc61c71c719497896f1c4d7135d3fa57f39ae9c26ba73574e683bc572484c160aec0d8aec92582c1497bb177721260b0576422c24924972124970955925b24d5e48ce276bf46743b584cd058cc00e3315a75d485522490aa28942a116190c6dc25a752ef5e5aaa76a259caa582ecfd5cfbed68fead1c26c1f91ad1fd34d50a0dab0a0d8b1b4bb8ea5da75d4a8f42a91249762a8a25518d44b3954b052dad7cb7eb6df6db09c8e47bbf753542836a141b16373569d41b49256158b8b124859244aaa63912ce552c15d35df576efb7426bb791fbe86cd9246451551fbb1648cc660adb908b1970869382bb21162a5cc62eecc708a63159dd8aeb3b3537faaf77dab5c272391ab5fd56bfa69b218bb65aa3e36b8f81b59c33562bb151f24aa8f82c1551fbb14b72582c160b152ecb31c162ccd1f28b28a296fd2dfaec77deec272391eefd34d := by decide +kernel
theorem a15 : Q 120 0x5096d42836ac28372368b6896836a149349552ba89248eaeaa8628955124b356546efe4366b0dc4c37e967d6fe1b099a0b0838ad250a3afa42a9224855ac51b6a15aa8458529be36d2a3d43ab4d62d446e7964b05f7d95bee57ecac272391fbe9ecd41b41b492154911d5d6aa169c2b51636b59ab6d214e5ea29aad5a6b16a6a8dbf2c966a2e8f472b7dcad57f2b099b9bd18acf66a0da0da490aa4896ab55aa845d550eb775acd7548551458ac5458cb35c7582b5fdaff2b91cadf72b09a91c16b5f159ecd145318ac8ac9d3c545b629d1d50e73f645318ac8a88a8b6c5d5914e0e8a28aa1c54550e2c288a89b5d145b689cdd1451751dda3bbddfbe965d57eb5709c8e46b57f56afedacd028140c30028400144028145397ee40b950281558421750c8170085000ac9c7c40180c0a0a000a11d80ba7626940b1d028abb702815989b258f9426bdf359393b22b4924855247524d6ab548542a50ea90a71f5134d62d4d5426cf963b29c5e6a2ba6b89cafd95aafe561334160ff159ecd48e1e8b683692aa249430a8542ac2a287074ac2a191b50a7542aa8a14a76abcd1b1f93588cf7e9ec97e7b28b9ec26682c1ee2b := by decide +kernel
theorem a16 : Q 128 0x3ef9f5d5be4a2a9756f9f3c94466a970d9f1c9471c5368e288cd370a38a28a31b4518da30a28a24b8514513dfa289edd119c4fd11d0d4ceeb53382d4ce2353388cd66c92231982c15d81b91914514582eb2145144515d82bb214514617514453dba23319fa23a18cdd6c5ffd88ca6e9add358a298c544564564564b62ba88ac8a88a88a8ea292d1451151151198b0a27bf4514513dba24b44663389fac57a1ad5dd7fb05ad5c4633346623145e4544564f5e2bac9e9c5645751159159198baa22a22a28a2e8b0a3b3151198a89e7d1851451451198ce27eaa9e86aa775fec16aa7683ad5ca63335ad506d06d7679741be9ac5d06c50d9e3cf0e83735752485521d9e6a83690aa288e1fd346351426ff964b0577d755cefb7dba133416a771586cd4924904108124924928525a849015202a4104104904901641240a3a9284068141240043908486b8abf877f8135ef82c5158820100020a20420920819100ac9d3c41056d85037000008108153072040840b6134a2694402c7448e8145258a6b1557e284cd05b25314eee243b788837105a624b0834c4126a140d88243b3c02000414415d0a4904a20144028800800916da091037b8107220829ac5898aabf3184cd058a2b := by decide +kernel
theorem a17 : Q 136 0x12ed06d5853a28cd3b1d4ea75d4b3f42a14ffea1fbd2429f9d4492aae6a23ebcb10a2ae7c46b9fd1ae7e26b9f75fec1623299acd4b3f4ea5da74552beedc7e9d8ea75249552bc22a892154492a952ea254bcb10a2ae7cd6b9f6bfae7e86b9f75b3bc1623299acd1453ff98c564515d75914c62b22b22b3bb15b6c8aadfb990f762b3bb16164556f9f3cc6c8ccc67f764c6cb27a764b6c96c66b8f56bfa23a1ab5dd7fb05ab5c46ad7119acd90fdf23acc66475d91982c160ab4f8db577c21c15d82bb213e3f22c15d8b1765964b6c8cc671311d0c66ebfd82c465374d6ec4c514fcea8aa8aac22a95d915915555586164542aaaab0ab0a6c5655c716556467892d6ac8cd96627eaa9e86aa775b07ff6aa7fdb15ca633352cfd3a9242a1544a36a156141b8335aa42a1466338955892d458ca2a1455cffb6b11ae7e276b75fec176bc992cd49249942c8b4f41b4b5485935d52450aa6aa1451154d5428a335446713f58aea4f5abbada5e0b5ab94c666ea6b4b3f4ea490a8551285422c2a11466b5485514d755562a6ab19621455cffb2b11cae872b75fec176b29ea6b := by decide +kernel
theorem a18 : Q 144 0x41b41b492ed0aa44930da486748362a15242a8a6aa1e9a31a9aa8507f2c752b5c5258aeba2374d65b7a1ba1317782c24e2b0d9a92753a90aa441b75248542a9aa8525d8aa22512a3aa12498ea2dc74574662337d19a93db66fcc163329ba6a49770a8506d5854492854292aa28958543236a18ea855512443565443e75119efdd499fad0f5098b9c164b158c4217c2209c88272209c8864942be888cc22509e061864238d02c83f0ce1861a058904345144908928ac4827124e2713892505f89c4c413e263a6bf71a1a2eb4416894d141ba4925da24368362c4930da490a8551d49348592475424924c81b50924c4138aeba2377d2d7daef0d5fec4f08fe4c366c92130582bb1d81b764960b058292e06c982c160aec84924982bb212505e48a82724b633119be8ced54384cd058cd61ee9b2207e424970582ba33146703724b0582a05e422a03e130582bb2116124921b9093ab84a01c984924662335fa33a1ecc262df058cc04e3329a75d48542a892152cfe2492cfd422c294af376896969eb5552e1d447df9621455cffab9fa1ae7e26b9f75fec1623299acd := by decide +kernel
theorem a19 : Q 152 0x259fa75429d2614e8a334ec775492150aa249762a8a3a9d2512a3a892621451988d73fe8ce26db75fec163329ba6a0da0da853aa14e8b1b8ec0dba9242a154490b2448924991124c0d921b1457626efabb7a1baeb57fb13d5ce530d9b2488c650ff0519c0d8b2466230519c84588c47670576422c45114668c28c446688cd1198ccd7eb15e86b5775fec16b5729ad5c463336227e3b218e92ec6d71f1d2618e8ae8ce4960b0582c0d930582c161249305761285724524574574662389fa33a1aa1dd6c87058cd61ee9a92492492852489709202a4248920820824820904124124054844829aa49763b40a0920020a8824f650e223e3ac61e0b14a6927524ea492443a49049015212449204a4054828ea4a149048202a0a219d2080a820921da050490010544121ae68e171e3ac60e0b14a61274241b082482082028420892490410a1b08281b094290010a0041001001059641240041510486b8d7f9438eba982c5298140a0502e31814320502b287f0288c8cc4150ee00b8001402898000081014461820c600a10144c847c26940ba50281454078145258163acfacd0c86eb17f82d9587b286f := by decide +kernel
theorem a20 : Q 160 0x526e000292c9f002c0a4bc00c80021480002011b6180019493b285737b9a3cc65076488ec8d5d946fa490410242048420492002a040104000800a2080000491f484f468744ff443f6469f02cf8529600a40a40a000010482458ed504107df06e705ff09170190dc0d1c055c233c004218604ec0908219600108f74825b6d81f5c243c1b7c17dc0642f033f014f08c70300000120e4347f8401051ee00002e400080403b021ec43c073c810865b4239f3f136b97bc9ef8909f119be28efc517e4347392c92492492ca37c975946ba33d18f8b24a6f145fb38eacc24a28a24a28ba8c24924aac925564c24925b2d92e96c955aad06e2335ffa5d7b547c35182d4653519a967e9d41b5da2dd3bd3bda0d8a1b457a29d3b036ea48874b5150aa06d6a90aa28ba68c6a242fcb10a2a07dd11baae711d0dd75fec16232986cd49428370addd2150aa2485512d542a1508b0c860ce12d43aa29151228c428a6bf657439588e56eb60f82d8be53d4d := by decide +kernel
theorem a21 : Q 168 0x925334d3a4cfa89974925ff95145ca8a22190e544347ff298f4c392ce7e62f29b92c8de39710f92c31f248208241144bfd3041108058205117482a09023dc0029ffc54bb8a627e48ce38f10b8a17f152be06000542000041007210800002a0a008188796db0e616c1239e44a7f794e6f294bf122fca96fc470f285de492582c152cf057776b8f85b912bf2c160b21d4574b72c160b05d6438e3892e0a4b90e28ef94555caa6f175d50de23b5fa61fb6d6131bfb8ed62bb59a04900000030020025020900a361b400014fce2a55c5397f2457698ddc54a78a05749248868591d41b4929e9228553550a42a2ebb2475d45145455a85145177515d15d19fece4f2319dadb647fcdc633f18ccd4924859247506d248542a8ea852150aeba942e9289d5475424931d25562bae8cc472bd18ced9584c6dee3198ac96682064a38000b180194100084978410200410000093f085f06ff050fc44f035f016f08e7 := by decide +kernel
theorem a22 : Q 176 0x489f790925c160ae8ce40dbb24b0582c15d90930582c15d90924930574985de592927245749558aeba33119afd19a93d50eeb1ebad9c662b74d4924920aa4194844924920aa0904924104105124000024f7a44ba3afa31fa2478f1c48f00ce92490aa48ea58ba5aea90a855356da42ad629ab6da6b16a6aa148bcb2f6a184b15d447c4e57ecaed9584c77ee30d78acf66a483692495493ce815144efa4924815124954815102a44922d5a5020a4eba443a4e7a31ba2438edc47f00be9273d24855247506d3aea5aa150a9774a1d52152aea250ead357351d50a43e58eb4d38f1d15d3588e56fb959ce561334161a7159ecd4924855247524d24b1d6142a50c290aa29aa87158a9aa87197156beb3515dd566e6b35cae472b55fcacd52382c33e533d9a04000002924000012004004d82824080002893150fe29d3c52a3f247f1d388bc54df8a9674920920a669b7483290512692490490e521120a249208208288200009071135f10ef0e8f0a7f291dc73e2278197 := by decide +kernel
theorem a23 : Q 184 0x49255449265d24efaaa28955124b3565563e4368a70d9e1cc9e55f0d929c81e277517a89d06c36924855227fd24c369275d20d8a8548361b485514d543d34635036a10df2d27f2c0df4d43f0362ba1b59bba2377d323a93dd34d05875ca61b35249d75215491d19a490a85535ddae3d4290aa28eba4a2540da84924555a8457457466233bffa33b5b6ebf982c6653d4d493aea5aa1548836ea490a8551d50a5a8aa250ba4a25475424931d26371d15d1988e56b5f19d0db6131ffb13c662b74d4924890dea8589261b492150aa6aa148592475424924c81b50924925b0d8a4b15d7626e9bf3a1ba6fcc161cf4186cd4924859206dd8e8cd248542a6fd4d506d2150aa3aa12512bb51d509248aa17508aeba33119ddfd19dadb758fbc1633c98ccd49249245b0824104924104120921ca42242241441000049b8889f876f8a0f85579493e3e712fc0e3a48b69209281d0414492410482490482082882000092f113ff13ef0ecf0a9f2925c7be25781bf := by decide +kernel
theorem a24 : R 192 2 0x124d24aa892503a49e75524e28955124b35654947e4368b70d9e5ccae56f0da8fc83e2870f381dc08000020a04142dc9000040840801020820b6d2c5a58858c72191c8a8af14f1e2959cc64af20b89fc50ef8aa37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24))))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk B p10u3d1 p10u3d2 194 9
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem a0 : Q 0 0x3a739f89fe5b839cb9c79c3d0f9bfc63c639bbc63cc39b79b39afd6eb730ef2ef9f5b357797ed9a7be79a3fbebedf749e1391c8fdf4d37533fd4cddd32fd5d19dec66e8ccc9dd31f3d98b9ecc3cf67bc19ecc1dd9597f9ecbdf5edebdb19977ebdb19be79ecb9f07ac17eadbedeb5b2df258cfb7a96b8ce96337972cf11963bee65c262cee307715c4f95fc4ff2dc1cadcabca9ca7ca5e31de9eb651e50f18e4fe4ef5badcc3f6df3fb64def2ef9e4cef7ef7f43a1b47bee93ce76db6da4be6d0f92b927923c4391f91b917d2ed1c89c87da5c85c83eafe9757e40fdb7cf1ff7cfed8fbd2e96d2ef9f4aeeb7584c2613399a6badd737e6b1f8f7e0c79ef6abbdf2ef63be3ae39ff37477df1c71bf1b777777751b4bc078d78d3c07b0b8cfbbbcdbe0f0783197c1d6d4631ff3187c1d6d46d2ea3ada8d46a369751d6d462fea37d7518bba8e962dffb36462cf6c679a0de8370715f15714fe5f2c51c4fdd1c4dc4bc49e3dfd623feb117a3fadd6de5c43c41eb6faf5ba5d6c3fdf5c160b05c8dc76cdf9ae3719a692c3ddb6e92dd198778cc39dd0df1986bba19e18e17ec2fab5185bdac2bddf58cc29d9dfd64b258cdb633a592c27c67db25bdfa8d46a3a5a8eb633a5a8eb6a309725b4b8ce96a308f0871183ffa0ef6c47bac1bdc6e0e0ce0be0afcbe5baf82782381f81b817c7bfadf5c09c07fd75bad80bd6fb6f7efaf5ba5d6e9601e53298afd15db37eeb41b8c01cd := by decide +kernel
theorem a1 : Q 8 0x41b4934925544928542ac2a19092dc1d4292a9370aae25544926d54da4df299e8ee7b5973d9f39eca3cf642f01e35e16e04f2492c160ab1f05762c392d5fe4577960b243acb0582c17590e38e24b8292e438a8fca2bb2ab7a63a37dacf7cc1ca1ed641e34e23f6b0afb5ab3c9210e10e0aec0d8b2455f65c460aec84588a28bae8b1144575185188a22ba896c668be7ae6ee332efc1903e0c65c66aae330174916d06d2554492854292aa289185428c6d428a8a3aea28a30a45125a2b9ecdbc96a9e7b2e7258ff8c788792c27c86a8e4b24924924b2a7e4baca9ba97a93e2c929bc547d925d4dc24a28a24a24ba8c24924aac925564c2496cb694e87e77e6ae5be4dea31f7518bfa8c25d46a2fabd386d43f5507753ff5edbbcb19bdf86d3dc669deea73a6fa6baec377b4cf4c775d4bf7601f5d467a8cc96334b7d52bef7ab2beaeba3eb5b4a725ba93faf2c6692e3348f35fa59f437cf758b782c21ca690e8ff13fcbada3ba37d07a33ba3c63c63a2fc63cc3a2ba27a23d6eb730ef2ef9f5b43f797437eda17a13c4fd11d0e93dd7fb0588ca66b343741e1b41f417d577a96c3681e80eeba386cffcf67ee7b3ef3df6c36f4eeef5b3d9f3dacf7c36f4e7b3d9eb9ee567b959e79ecf1dddcf76b3dbaf4e7bad9dfb0bcada5dddceddd7a7b59d79ae2658ed1f6de1334160fe2b := by decide +kernel
theorem a2 : Q 16 0x50a0daa9362760f41b59b63a49c49b03affa0da852692aa24971d25a75543144aa89259ab2a547e436bee1b50f0da0f99f95f86c95c7bc57c3dc19d241b0d92a249250a8577cb5545112a24892da863aa369d45b24925124eaa0e82e74fa99beabdfa927e0c55db60bea141b56141b66368371d41b4906c36a96d44924aa8a255313c4932ab29965d5e7753ff539f74cbf52471e714f7415d429269768364c6d06e12d06d24954c8cdb1e249551444a8922492512486d77c369ee1b397bd95b86c8fef63be1de09e92490b206dd492150ab1ea3a92690a8551d509289d5a8ea849263a4aac669de81e71e332af6d91b8eb8a38cc39c66bae973d06d42836c86d5710e836cc6d06d25c74992da8a06dd4b95144ca8a26596532a7ecbab7eea73a039c3ba54fab22f1cf13f7437d2494296dd55124a18555144aa8a149585431d4e2eb545b9daaf34a5fca6fa439ecfdcf662e7b5af3d9138df89786381ba0da0da4b4e92aa249585433b55a863aa150c2ac2a28aee955157d253b55e6949f94d747f3dacf9ecfbcf661e7b21f1b71270bf02f := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (A (s a1) (s a2)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk B p10u3d0 p10u3d1 24 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem a0 : R 0 1 0x36e2fc5b8afe5f2d078a713e25c4788774feb50e1fc3bfaeb75b0df5ba586750f5ba5d6c2f9470ae13c2383f06e0be3782703e05c07807 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d8
def R := chunk B p11u2d8 (fun _ => none) 0 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d8 i n := chunkSafe noNext ok
theorem a0 : R 0 1 0x0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d8
namespace Cp11u2d7
def R := chunk B p11u2d7 p11u2d8 1 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe Cp11u2d8.safe ok
theorem a0 : Q 0 0x82080876803803b801e007 := by decide +kernel
theorem a1 : R 8 3 0x29041041069041041a41041041 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (s a0) (s a1))
end Cp11u2d7
namespace Cp11u2d6
def R := chunk B p11u2d6 p11u2d7 11 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem a0 : Q 0 0x10440402083483481fd80b8201040208348203c0382083482083b6d01076d81076d81010015200000 := by decide +kernel
theorem a1 : Q 8 0x820225209c000492160e603c100007000020007000020edb020820d208 := by decide +kernel
theorem a2 : Q 16 0x494c901bd23b1d8ee91d8ed0ed0ed0ec760dc0f823b1d8ec143b43b1d8ec7605e534c901780f1d8ec138ec768768768763b05e01e0 := by decide +kernel
theorem a3 : Q 24 0x200001041001005348000041040400548000041010408000010208008001400000081830020 := by decide +kernel
theorem a4 : Q 32 0x202383b6a410410411e83683404708304000820000252efb399a33d06080052000002083b007fb61803f186000041db6 := by decide +kernel
theorem a5 : Q 40 0x20c041067d528180c05041090443b1d82a20020020848221d8ec151001014c0201009b69b007e04001000280000081013c1da90410411e83683404f083040008200002 := by decide +kernel
theorem a6 : Q 48 0x4040021000001960020005000001020028000008100200888000040248241088240a910020097d96080014000000810002800000142d2 := by decide +kernel
theorem a7 : R 56 7 0x8001400000408004400013c0010202b83b60400400414000023800054820823d06d0680ae10608008401a62000002b8002040008200002 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (s a0) (s a1)) (A (s a2) (s a3))) (A (A (s a4) (s a5)) (A (s a6) (s a7))))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk B p11u2d5 p11u2d6 63 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem a0 : Q 0 0x1040007041010040401000002000c01c204200842900000004140d20c40d222069618ec1618310208292082a820924820820814100150024820aa08249209041040a0800a8012082a8209248208208141001500241055041241041040a0800a8000000006580000 := by decide +kernel
theorem a1 : Q 8 0x124861840961121b4c82db2ab64924305840965121b4c82db2ab64921861024b0892da6416d955b008020254200008000210b0950800020000002020084010000100000000b640006819dc000208000e08202008080200000400 := by decide +kernel
theorem a2 : Q 16 0x924820820820824144100150000802025100000020084a2000000c000025960000076004b6c06000caa008082000000092010010410082082cb24100044924861028100544a2c948b69b4cf9 := by decide +kernel
theorem a3 : Q 24 0x9041048202a08243b40a410004492402002010082002cb2410000492400000000400596482000090000000800136c30000039020920100102100904102116da588699800e391004924000000004005964820000924800000000800b2c90400012492482410410410482882002a00 := by decide +kernel
theorem a4 : Q 32 0x2490000402010416592080002492002010482002cb2410000492490002080410596482000090000000392c00000000001c96000000ac772160ac1f4a8a948154d3152a9062a52b4c56160d2aaa92082412080a82090ed0290400112 := by decide +kernel
theorem a5 : Q 40 0x195430780820000000064065480010100000842c04a8400010000ef0196c12db01804920b0c8288240ac94592916d3699f200000012cb0000012402002010082002cb2410000480000596000000 := by decide +kernel
theorem a6 : Q 48 0xe06e0bf0c013820100804e60102e0a6f39b0d86c3618618000200f8000a40001001029000381040208200bb0c10080c3008041005c0005200070208c08209cc1003e900804020020804020078000200008230209cc1041041a41000 := by decide +kernel
theorem a7 : Q 56 0x809e1040208114d2800002084f106001d8000c0001b0086c000704f04108e08201069040208208041041398040201041a410010001840011040430c161d2000002083f041c30d00201041a410000401f00800b0c0000800340 := by decide +kernel
theorem a8 : Q 64 0x82080410413982013d201008040041008c305f008046c00000c15c0201d800000702083810404f00804020d20820820809e0000814800007020804104e608200f8040201018601000036186008398040001011c20800820451fa56000 := by decide +kernel
theorem a9 : Q 72 0x12410410492401542082b150800004820820924802104018a8480000070208c08209cc1013e9008040200208041041040208209cc104047a40201008a4104020838104020020820b370440400ae0820827304100fe9008040348a4104020e39820dc020101862904104166e010400be0820827304100be9008040219c5208201 := by decide +kernel
theorem a10 : Q 80 0x4921861064b0892ca2496d96c924860b08325944865124b6cb64921861064b0892ca2496d96c92186082052044496d145b65b2490c304102902a24b65628b6cb6490c304102902224b68a2db2d80401010210000080210210000 := by decide +kernel
theorem a11 : Q 88 0x494c820904104820918748353829007c0004000120801cc3b89043986f10408001040843b58000041bc7610ed42c7681a40043bd1f81bd86230e30d86082c361800c94c82090410482451874830520078000 := by decide +kernel
theorem a12 : Q 96 0x120821204120904921da0504a8000092482120410482490ed028200002482402c12402c1209048a0bf16e0c148af00fc00024104240820904921da0504000049043d3008253291dd21de9060a68fb0c1807748a706f2401fe0920160904824504f897060a447805e00000870ff00004101147e900004e009299041041209140df4830520138000 := by decide +kernel
theorem a13 : Q 104 0x482084810482412487681412a000020800104081da00000104110180a08154820a068fd22006204027082010408a3f4a0004820848124120924876814100001120821204104824921da05040000494c82090410482451874830520278000929904104824122831e9060a6660238000 := by decide +kernel
theorem a14 : Q 112 0x39887c018301dc001cc0183f8380c28d04c25201000e400200248040001009041229b6822017c0800924020000804820114db41100ae0400408638ec7610ed42c7681d4818165820822030105040aa410503a8fd220062cae5461821335554aaaa9552bb6576caedb20800020810876b0000 := by decide +kernel
theorem a15 : Q 120 0x24820820924802a8410562a120000120821204920904921da0504a8000090410902482412490ed0282000021ce0c710485cc7382fc4121731cc5bc922a6178e704f88242e998e625e491067 := by decide +kernel
theorem a16 : Q 128 0x8418040000401083030ec0ec0129050681041082047608301050008418081000040000000000c0040800008300000018678db600080019e01000000401010210000 := by decide +kernel
theorem a17 : Q 136 0x21060100000040108304000000021060020054000008000021060404040520000000204000287040405200000002041041001a41a5860820c04154d20a0d0008ec14a90506810011d8292 := by decide +kernel
theorem a18 : Q 144 0x34828341204148243b1daa0a40a008418090200490000000042012400000000000210604408008400310000000000000210600d7408008400310000000000186b802b3820804200840000040204107028106988034c4c3a5863b041060208201083010202000002 := by decide +kernel
theorem a19 : Q 152 0x2106024080073a48000000200850e02400039c2000080000037c10010803100000000061be00040000081000000d900000020d2402002010082002cb24100000924800000000800b2c9040000240d20ccf412041052094271daa08301041 := by decide +kernel
theorem a20 : Q 160 0x418c00810400420c6509c00002000000002106024080124000000100428701204008200008040021438090200410000080408418042400000408400542082000080001083012040490000000 := by decide +kernel
theorem a21 : Q 168 0x2d90001a0200000841803bc104004020520820000040000820c600010208000210600f7041001008148208000010187b802b38208040229148000c08230ef081080210a40006041041a41a4106906900d20d2c361b0d8608281080490000000 := by decide +kernel
theorem a22 : Q 176 0x1041008208a41008041618001041041041a410231e83683402c20c1041081a4104106b1e83683402c20c104020d208208358f41b41a0161074d3b03dfc134139b0c260e6c199e0003fc1001008a41040000430ff001000008201083010200490000000 := by decide +kernel
theorem a23 : Q 184 0x20e0531e83684ce2df84182083b0298cdec3cde2db822e106083844c7a0da02601610600000188785b640000020823020917041041c1a410410c300104000822e001887d22900004107000040a40000001040201000000 := by decide +kernel
theorem a24 : Q 192 0x47c1040000041000010000000008f8200000208000080000c47c0008001148000000208201041001a5860d20c40830103014800829bc01810586000410904120904920824104104000018c2d844c7a0da0d00b083 := by decide +kernel
theorem a25 : Q 200 0x82302082027820820004014d3482a9a69a411d82a7c1341399a6839b0667eda1bbece69bd37e6d074d20d34d34d20927061b82fb04e69bd37839b05074d3482094c17d827384e1307360a0e9a76c094c14de09cd861307360a0e9a7604a60bec139b0c260e6c14182082302082052080082c3000201 := by decide +kernel
theorem a26 : Q 208 0x20804124e0820853e3d0cf68341a10608001a40007a2dc6805825e106312fc000010082082000004080761131e83683402c20c104520820853e3d06d068058418201db61131e83683402c20c104520820853e3d06d068058418208229041041ac7a0da0d00b083 := by decide +kernel
theorem a27 : Q 216 0x41db086e3d06d01300b08304137076c0a63d06d01304fc20c1041070208298f41b426700b0830083b61131eb0ed06809841d305208041047a14f83683402c20c104137041a4104106b1e82cdc1a016106082010690410429f1e83683402c20c104020d208214f8f41a2e0d00b083 := by decide +kernel
theorem a28 : Q 224 0x1053c1d814c7a0da0260ab841820820a7a069041041ac7a0b3706805841820e0531ed3680580984182000690001e8b71a0160a38418c51d000004020820800001020820d208298f41b41a016106083814c7a0da02601610780000203208000000 := by decide +kernel
theorem a29 : Q 232 0x41a410531e83683402c20c104520820853e3d06d0680584180415704000000104020d20820853e3d06d06805841820821034820820d63d06d068058418208210348208358f41a2e0d00b083041042069041041ac7a0da0d00b083a65208041047a0d60da0d00b083 := by decide +kernel
theorem a30 : Q 240 0x103263d06d06805841820d208298f41b41a016106011e8298368345cf173c0208041047a0a60da133805841820d208298f41b41a016106a61131e836875805841c019c0600820843600534d3482094c17fe09ce13a6f07360ccf := by decide +kernel
theorem a31 : Q 248 0x802200003d16e3402c15f02b18afe000042062000000400c000003b0001100146586c30c0040809200000000204248000000020820d208118f41b41a01610601083012040092000000 := by decide +kernel
theorem a32 : Q 256 0x240000400008209659040000000048100200a40000000001204040a400000000010202044400000000f18ee160ac1e94fbece66e6cd1588df673ccf9b37c632186647602c00400 := by decide +kernel
theorem a33 : Q 264 0x30c00a008296700763b1001400710fc36000a02410424110484420490ec760a0950020120821204104820921da05040040494c8209041048208a30e9060a4107020092000000080405016d94400002480400010082002cb2080000492000000002082cb20800004900001040108204b2c82540000 := by decide +kernel
theorem a34 : Q 272 0x2480400010082002cb2080000892000000002002cb20800008920821208924104142ee3b1d82a200240248208482248208285bc763b054400480491774120852de8208212088763b054400400c060020b618000048008000000801618510000012532090482530410414b3b0d860c06022e04e40 := by decide +kernel
theorem a35 : Q 280 0x830182243b041043ec1ccd3466c17f02b04130e5ff40410082810cfe284e3b06020c0500000301009b0c008000200248040004201208008b6d2c11023e040204920100004020800b2c90400002490000080002002cb2410000080010200090290000000010202052000000 := by decide +kernel
theorem a36 : Q 288 0x3197c0004206200000008631f8040840c4000000102008800001e8b71a0160c7815a494f9a73373668ad243b53e69ccd377b8ad253efb399b9b34563b4912753efb399a6ef715d20bece669b9b30e2b := by decide +kernel
theorem a37 : Q 296 0x31bf400598210042000019f80e1c0c0020032e0004040188000000230e06806858db60b2db2db4c8104bf806dc000400135e19f82000b6976d9025e04e40869ccf8180000031a7c00998008081110000e404820919f41051241042208152200400d6cb04011000003d16e3402c1971e3 := by decide +kernel
theorem a38 : Q 304 0xc73c020204021034c400001e700040808089000026e001e8b71a0d077c0ad24120820945100003ae27b2d94d39ec7e0ac1004400007a2dc6805836e0560800a00003d0ddf1a0160d78158200069007a2dc6805838e10600000001036db0020071c000df8c71f0001008208200002 := by decide +kernel
theorem a39 : Q 312 0x600004000040101006200000008600040840a40000018f780102029100002ae000102000900014f007a2dc68341ef02b920100004024100016da688147027204867c0006140008d868000b3000800831df18040804204188000027e00002041d7070298f41b404c1e7083 := by decide +kernel
theorem a40 : Q 320 0x180010210290000000c63f00010103100000004318f000200280000010348283412041482509c76a820c0410695152902a98a9548315295a62b0b0695554237fe734df9b4de2b0401100001e8b71a0160fb8158c7df0000210310000002 := by decide +kernel
theorem a41 : Q 328 0x100040801089000000004001020289000000249000040201041659208000240834820a63d06d099c02c20c02106024080073a4000000124900020804105964820000924800000000820b2c9040001203000204040a400000 := by decide +kernel
theorem a42 : Q 336 0x420c048100248000000000240808148000000008109200000001004251000000210b0950800020004820aa082492082082050400540092000020802080096590480000480000800010012cb2080000 := by decide +kernel
theorem a43 : R 344 3 0x810004814800000000810124000000010690414c7a0da0d00b083 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (A (s a6) (s a7))) (A (s a8) (A (s a9) (s a10))))) (A (A (A (s a11) (s a12)) (A (s a13) (A (s a14) (s a15)))) (A (A (s a16) (A (s a17) (s a18))) (A (s a19) (A (s a20) (s a21)))))) (A (A (A (A (s a22) (s a23)) (A (s a24) (A (s a25) (s a26)))) (A (A (s a27) (A (s a28) (s a29))) (A (s a30) (A (s a31) (s a32))))) (A (A (A (s a33) (s a34)) (A (s a35) (A (s a36) (s a37)))) (A (A (s a38) (A (s a39) (s a40))) (A (s a41) (A (s a42) (s a43)))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk B p11u2d4 p11u2d5 347 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem a0 : Q 0 0x41000000a2d9c20a4804004010420800516da581656009c72391cf20400000285b0829100008020801000a2db4b02cac00b81c8e79020000010414800804020400820516da581656003c72391cf200000020032d9c4136182ddc0000092412a01f4832905002e924820aa08249209041040a0800a8012492082a82092482a905001e924105020814100150001a5000158c0070000000000069b0c014c01c8100003803389c0000006580000 := by decide +kernel
theorem a1 : Q 8 0x10c0401c1040320ec00004410008080200002000043180ae1004319c00002020084010000100000278ccff0000000b64000680f570301808e0001941000803000002208001b821efe0840108020000200018601f80058c200370c670410178000810218b9800110140d173db10f10c10f10c10e16c10c10c860000370000000802321800000803400400bc400808218907008022940760040007000618604e830c30c30c39451c01251c8ec4edb0a086ce249 := by decide +kernel
theorem a2 : Q 16 0xa8c3254b6165460872aaaae41602e18641614aa8655549e2733965650b6572b96c10c32540ee16546082555590582b86190595a5543019f2cacbb2b95cb6030c9503f85951821335555720b0c30c82c29550c05fcb2b285b2b95cb6482c9503b85890a2807f092490c16102584486d320b6caad920b2540ee162428a01bc24924b0582812584486d320b6caad82082082128012480400812090400cacd201820116060338c0665043017c0010458082542000080000000ae0083013c00000000201b6c301c81c800d := by decide +kernel
theorem a3 : Q 24 0x830c861a0505790a08f14d330970d029a51a9069d29582bb2e1f4b952437a65738bf0af4bb2aa8186430d0294b7940438a695861a05286f4a30069d295286f0576974cae6710f4bb2aa818644ba30a48c332077b0c30cc8451451c8e04ec4e263bb13b1389c49206190c48c166453b0c34190c8828e4702762762490de989d89c4ec492824811e30cb904384920b0c8288200aca2c948b69b4cf94925d8a855b3a8bb492ec542a8976493216e25d7924c7498bb2d8380db01860051b6c36180dced81c003811003482ca2f605945168ea75399a69 := by decide +kernel
theorem a4 : Q 32 0x12412a0c740868280bf4924904820820820905104005400081816e006401104002bc0010040412880000000c00af60538180186026186db69b6db6db38bf0e705b025c0c310f5209f03b030c04c30db6db6db6670e705b301c0c014f861d827c7780cb6096d80c022c0c097033282c0660380065504580820000001802b005029178038941223045aa3b45a2c1a4768b011786c48d99016c4ec3004148bcb6db6db6 := by decide +kernel
theorem a5 : Q 40 0x2000010282b08506b8524000102102004102082db4b109951631c88180e0400002050b6140678522000102102004102082db4b109950c8e440c0709209206b80021419e92000000002002cb24100004a490410442490410480580100c11168b1482cc000640d800a840000e003210009000241401008272db33812090820c8492482082092492410412490552112092414412002a004924818e90410412492490482082a9005ba4120a2092002a0049240bf4820820924924820820aa4015e904920a2092002a00 := by decide +kernel
theorem a6 : Q 48 0x61839c0000000000100036d8600002c6072040180e041a000480cf0a48000204204008204205b6962134cc58c7220603848090000240400000014c1008041861809019e220900a0d2037c0020a0cf0a48000204204008204245b69621310c00dc72202184a4929904122122a608244244201609109122e90570f1094aedc00bc72203441000008204288c2920100028420800516da58265464c040d090420000104082910080028400800516da58265432020684924952da8924955144aa31a499559577a659 := by decide +kernel
theorem a7 : Q 56 0x82480080400480000082481ee010104b0c855b3801540040240241240f70004283bc2480400402000400596482400012082082084a004924800800820120801959a28304001000008104148000204204208204105b6962132a0a639101a024020000920000804100104125964824a80102184808000040820a4004140810810020910516da5884ca824722021848410402014081415882837c29201001021021208204205b6962134cc011c722034410400e7020505620a0df0a4804004084084820810816da5884d33003f1c880d := by decide +kernel
theorem a8 : Q 64 0x93800608f8000000392c00000012090000a12400010080410012cb24120005bb84924924814a24924924815144924815529128920544a245ab4aa8106492082091415842841e2a6410488488402c1220a208bd20843e21295414c72203524904208a0ac280ff4920824124101504824876814824a80103624924924820e8208507fa49041209040541048768148200089082000010282b08507b85240200204204208204105b6962132a0a639101a041900040a16c280ef0a44000204204008204105b6962132a191c88180e12 := by decide +kernel
theorem a9 : Q 72 0x1d855c01828e000000165800000904920a784028e1248040040200040059648200009002e000810080c001020001d8220439001ccffcb61844242da40ff485514490aa28813e8c60875133fe5811f86ad9d24903dc0010a13f0104924920812105020a04804005964820000924826e894284bd475242a15444a2576a224984c0d86d0480010a0cf0024900800a0010010016592080002482481ee0008506784900800804000800b2c90400012 := by decide +kernel
theorem a10 : Q 80 0x824000a033d2400002010010010cb2412000598480170140028405080a30000a101420186083184050500764f4a05c00718482b024000084080800004080a60804884d84ce271824242d84124104101441028b674900800804104100125964824a8010598482092082080a208145b3a480002010400400496592092a0041661248201570821429e12480400402010400596482000092482490493a104824124904104014e9042823d21121da057208741200089241074826e2a15d504692150aa20b3a31857d4404f96049e1ab67 := by decide +kernel
theorem a11 : Q 88 0x208000040a2d9c2141ee14900800810810820810416da5884ca8c98e4406848242000010285b0a033c2910080102102004102082db4b109950c8e440684809000040a0ac2122c00102004122016c244261072200901000008142d85027e148b00040a06c481b0b01048820b6d2c42654323910301c24208000040a0ac21426e14900102102d04102082db4b109950531c880d104000020505610a12f0a45a000481b0b01048820b6d2c426543239101a1202000010285b082910000810810020910416da5884ca8647220603848410680010507bc900800810810820810816da5884d3300571c880d := by decide +kernel
theorem a12 : Q 96 0x1864a96c2ca8c10e55555c82c30c320b0a55432aaa4f1399cb2b2ecae572db018615e61859c045f01a61809861b6db6db6ce2fc39c16c17fd29830c2b40a14c1b0c24c10c268b09a2db60bbedb2bb6c25186430d029457918c2be29a421f84b86814a93d28d4834e94a952782bb05df4cae717e15e9765550a8c32540ee16546084cd5555c82c15c30c82cad2aa182df96565d95cae5b000000563055c0000000020006db61800002981c810034410000081415842853c2920100102102104102082db4b109950531c880d09000002b1828e000000008001b6c30039000640e4080301c0 := by decide +kernel
theorem a13 : Q 104 0x8008000041908040029a0100136c2c18941b12002811249042090249248e6120820920904904921da05049500211248210481249247308208248209209243b40a092a00422490420812492082082482092092487681412540084924a6410482452487310410488412412288ba4182524301870208080c3800039a0000002052300020040020900001020924d24020000820820924965920920020b301200002041249a4800000820020924965920920020b308445b := by decide +kernel
theorem a14 : Q 112 0xc060eb81b0d80c28c08d48396db01b4a30140c30c039e1c70dfe830c3039e01b7c033e0d39d34e0c780570f4ea765b6c2ec6ed2c00100000e610c1af070c301a0148c000020000860800306bc20b045d28000004069c00254060cfa2c6180c11780002000c100060cf840045a2d60000100002032e00001cc60c7838618603000008001174e986c05218f88b48b5b52a9d8528e042c8bd16 := by decide +kernel
theorem a15 : Q 120 0x2042e000734060dbe18603045e000080000210000080386180d1048ba50c000000805b0c20f180381c8bc30c73c0e1361b6db000081c60ff84080f3841001040845d2b0006043ef9161ef80020879c4030a00d800300000000100304082764000000000004000811b063e000500000101df00000e786190000205230000080002 := by decide +kernel
theorem a16 : Q 128 0xc100001843e10082c1174a18000001008614a408c08a08290000481430041043c8240a458ed504100004400007300883075c1c30196ee08a18c2c11160a2e9180000218068100808208225f12bc04100820820da082c170080600401178209a08209cc101cfa402010080082010000000738060e38386032ddc10217c0028b18000002004300d001041b4160b893c48e080408fc1023704d06d04e622739804020101df10786fc1345a0addc5a09cc2ddc10d3a2d168b4583412180c383410c1a000045e00000030c00002001a00008113800803087f0c30c05201000000 := by decide +kernel
theorem a17 : Q 136 0x24164a8a7c2c2851414b84924b0c1040a408892d958a2db2d81030a3c00032820050e00080202042000092412a27f483290504ee924820820924802a8410062a1000000004099c2080001cc00861038386180d104cbfa500400000100800409bc2080001cc04307fc1c30c0688265fd286000002000402c082089bc104400820e39e0407de9041101148040201001040208209385186130670a0db8e630040203de09a09049048248241251452288241241209048241044de08208226704104104104100820827304101e7a40201008008201 := by decide +kernel
theorem a18 : Q 144 0x80001000e0324161852916300800805400000011400050041458e06000a008051051d820007063f0c30000b176120924916c2c3041249245b0b01708015520428aa592a934b3294504ee96d96c104924856e1618209249214f8582b8400aa81554552c28f4a2827f4b6cb601249215f85860824924854e1618400aa814145525850e94504ee96d96c92592a2b70b12145057e12492430584192c224328925b65b24964a8adc2c4851415784924960b08325844865124b6cb6482c9514f85850a282a7092490c304102902224b65628b6cb6 := by decide +kernel
theorem a19 : Q 152 0x1de17b8ee0ef045b0c4c1168b10445b0c5decbf82e7c1168b459cc445a2c59e8b45a2d168b08b1622e22d16083b22d168b458c222c4db0ec0b7c768763b16b848bc3b08769163b40ea40c090c01da2d162cf1d803b1691da2c760523ba69a570f8600763b45d2a804104102098020814104200816904100840a0220502810502b52cbfa4034e8b6081081041041126008320214044a4104021028088140a07661d201a4100ad16c10210208208220330041079042050239a4104021028088140a07665fd201a745b04085249253208241229248731041041458f1096402c80591174830488065c0839104 := by decide +kernel
theorem a20 : Q 160 0x114a64197c1041464f04524825900b2082c80590412091445d20c1480e78000001146005006000a00144145fe20a8b045cc014400e0e3e02e946005140a0514d9063e317830f828c1e0b2582c398b21a73167ae1ee7055c3875c37f28b28a28180005004145fe06000a00028ec11001400706df0c30028100c00028020180020100828ec11001400706bf0c30028100ec7610c0763b0731d8407785bf0b1d8ec763b03b150ed523b408ed0ed6858ee1748c142c4d9163b1d8148ee9469148036d8763b085cf80ec763b39843ba45af0b1d8ec763b03b150ed523b40ec3b85d23050b136 := by decide +kernel
theorem a21 : Q 168 0x249208209048a490482016082412288ba418253d301ef020244124834f925320d1e0820b24a641048209048a22e9060a48603ce0001249219fa0821464e920821204820904921da0504a800009249040541249048242409041209243b40a080000010090140104002410080090490cfc0200496185002a00002492433f410428cdd049249208481041209243b40a095000024924a6410482452490e625900b20164104824511748304a48603be041c8820180004140c001400051051d8220028008986180828c9c0145005 := by decide +kernel
theorem a22 : Q 176 0x924921bfa406ee9241042409041209243b40a095000000c00102140828d3c0c00144084020a3b044087200383ff96c30805022490aa4183c490a8e71234e62d7436f510d9e58a0a92490410902492492433f410428d7d241209243b40a092a0041508449249248b6903a24924924920daa920548812524aa89240aaa93224924c35694082924820840924924820851aba082412487681412a00402092482084812492482085193a082412487681412a000109241a7c824104822914824100b044836209048a22e9060a407dc0004 := by decide +kernel
theorem a23 : Q 184 0x28141146005005100c63028640a19028829cd16080051003841f80ba5180a0501249241042409249247309202a40548241209243b40a092a00415084082000c8041600208103b430015000402a0249241042409249247309202a4054820904921da0504950020a84224901c3a410a37f49208212048241209243b40a095000012092090424082492482412480b7d202a422487681e504aa49800009242a9068f124d5f151ce2469cc73e872ea21c7881e58a0a00ec70e80c3774100004102076b0000 := by decide +kernel
theorem a24 : Q 192 0x924d20ebc0020920000020400824536d048808dc08391040229a41d380041240000040801008a6da09101178107220924925320824122a60820828d3c4b2016402c88ba418244044e041c88201800050041469e06000a008051051d822002800e10fe1860051401606e4924a64104824924873104110828bfe096402c8059041517482b87822021702010534c130a690a91dd348a52a5034834d3b22011821d8569a477b0824000028810120819100a2050e74c0040845b09108201401048000051020241032201440a1ce98008109b0910820140 := by decide +kernel
theorem a25 : Q 200 0x9241000048000008200209259641240041508494d320904a6032610534c82054aa441d8a6594c14a54a06906917bd20cc2688768b06608769097e91ded249248c17120160920828e9e2924873120820828cbe212c805900b20f7c7ae0c1220257020e44112492082120492492398410414193a41240548448768141240041508494d32483bfa6610534d273104a65208c7c762996530532ca60348348bbe90661344cbf45833083b8849f48ef692492460b81dbc1241051d7c52490e62410410518bc425900b201641e78f1c18244048e041c88200077e3b7800000398830c3c1c06140c2c13065fd2300072008fc0100e409249299041229248731041041460f1096402c805905cf483048808fc0839104 := by decide +kernel
theorem a26 : Q 208 0x492494c8209048a4921cc41041051a7c425900b2016445d20c122026f020e4412492494c8209149243989041041468f1096402c805907cf4830488099c08391040824904004044900800020820804965904900105421004920800808920000020800824965904900105421124924104240924904105067e124054844876814124004150844924904109024920820a0c9c2480a90890ed0282480082a10892492082120492492398482082833f482480a90890ed0282480082a1089249248212049249239841041419ba412405484487681412400415084 := by decide +kernel
theorem a27 : Q 216 0x1200002041249a4800000820020924965920920020b349249041090249248e6120820a0cfd2090482490ed0282480082a1089249041090249248e6120820a0c9d2082412490ed0282480082a10892490410902492491cd20824141afa492405484487681412540082a108924920821204924923984120a0fdd249202a42243b40a092a00415084492490410902492491cd2410507de924901521121da0504950020a8422492410424092492490fdd0410a3ef490482490ed02824a80105421124920821204924923984104141aba412405484487681412400415084 := by decide +kernel
theorem a28 : Q 224 0x3b1d8ec21f3e03b1d8ece63b087687748e7e163b1d8ec760762a1daa47681d0b1dc2e91828589b020820820880cc0104139820840a040e5e904100840a022050281d4b2fe900d3a2d8204249249242b749540a4924924853e92aaaa0a8815550555548aa481203a5141ffa50b5694082004100000730821870e0e030a061505821da008015000402a0249248208481249248e6120820a0dfd209202a42243b40a0920020a842008200000e682186ee0e030a06150580ed0c000a8002015001041041101980208273042050206df4820804205011028140eccbfa4034e8b60810800408fc2080001cc0430d9c1c30c0688265fd286000000402 := by decide +kernel
theorem a29 : Q 232 0x603ba5600a45a2d5c11191ca824774aa08ee91d82a808bc16c48d89db12122d0c010476daf5b6db6db6c061883e0001064341840105b5e000000010090c0db6008643139043caa48241088249209041051040001086b9ecb6534d05c15c00100011306809ed1834103c0ac00001882e062078c36c040001000081e00d28008400c0145ec0000409000012482082051490410412200806081448a20c122100409104 := by decide +kernel
theorem a30 : Q 240 0x8580012041000008600482052000000000210600008580000300000081080580d8021020945d2800010010830001900410bc6c08148c00001080200000016c86000000000069481049d80209c082420905b0041042f4120922c76a820c0410516062138c06b181995e00008418c91600008000000043183389180ace44ba077b0670c41f190c3b64763bc3ba42bb324afff664969be272bb2b92d95 := by decide +kernel
theorem a31 : Q 248 0x1861813a51861861861ca28e00928e476270a2e1810f021e000c060108161800004020000000760000480100800087e124000000000106000087f80030c30c00000000000c28000c437136d80000c000010830010dc00087a0206458c076000004180201482834010410b00082202011d820c0415248208220a29208209028802050440a245104981224804880a0a2 := by decide +kernel
theorem a32 : Q 256 0x1b0083000d28000008c8600000000041e1482834082102080000020811d820c04140020d20a0d600821820020804021028023b04180828104104020100a0c8ae830811d82089e0894100821b8201008ec761b5e0d2bb71d80a8480280a4141a008244704108000800023028b041808280c000000820700002404100010020b6cce04e240542081210db0002c34a004105820800000000020195e061800058c00caf4100420c0480490000000 := by decide +kernel
theorem a33 : Q 264 0x103121c0002d9c000841808100200000200641a070c47f000000083036da6c00c0023b8000800008418042000000400180418c800011bf000821e041fc365ff8d90602c00006000418c28007380008c30000010602000008c06080800210601080000010180c4670000b670060000010c0801085200000010206188be000b6700824570000484000410c14181b021e21e21e0430432189c8218573 := by decide +kernel
theorem a34 : Q 272 0x2062578008600657821009200000018529604020a40a0900000824122c76a820c041040c000004184102080002180430800080420b6c43d88795039e44e410c86060310c0002d9c000841804218000000200603129c00058c10280caf4101800001630420c088204021006200000000018624f80058c20c125c20412478000218b98810001043083102db10f10f10f10c10c10c86272086430082091e20008185980204a4103ba400000040002106010b0200001083082000002 := by decide +kernel
theorem a35 : Q 280 0x2412010a10a90000000010016592080000400230000022086001083012002480000000c482010498e0825f828034828341200829049163b5410602082002161812000b0008227a0b6db0d80042c302700160010447416db4d8000001060200000000025becb0041f1800000301896e0002c600657a0800084180902004900000000082010004004082806d78040000 := by decide +kernel
theorem a36 : Q 288 0x10c6000000aca0c225d081d8a0e0004ff009ee160010020b6ccecce5406591190cb2020922d8586102490584102416114195c4e5229b6576c00008600216008022d80000218205022080310000000000273e009000240a1040e0000b67020400043202056d99d89c486432104090850086313bc004200004e704004200c4000000000c326fe199fe004000001b20000004180010811800010c00caf41600009240000001049135c024042933c2480400402000400596482000012 := by decide +kernel
theorem a37 : Q 296 0x818a4e0000a3e00042d9c04810020800020100000000001b6d800000195e010c018000010070820410000b67010400040082db32bf65dbe240e440810d95e100002103b00002180120b6000008fe004824800000001b00000284103b000145c04100010020b6c4ec4e24024910904920000840040e00000048248000000000804800014040e000047701000804000adb13b1380249048409240240001083012070c4b700016300143d040e0000011bc0090490000000 := by decide +kernel
theorem a38 : Q 304 0xa52c0a408210012c9168b54106020820520a0d0041e41042c00201040001c0a2c106020a18529600804905205048000041209163b541060208208000297800a4e8200108301204009200000018000641a61a008180cce40000a1b6c427db343f6576dac7b65dbecaedb6c0463000001064ef41844df26b840824c700a0e002438082008040082db14df6687e540e7913906a0c10314bc000147d0400210602408012400000010180000083b1a0c267f933c204125f8000218082000200416dac7b58f2a073c89c8b190c2 := by decide +kernel
theorem a39 : Q 312 0x6c0155c68000000802321800000800680082a780402002391a50700402291dd23b00200020818a8e00008600657821009200000018529604029028240000209048b1daa0830104103000000860020f380039240008040d86d8054240200c6310c0053f000008340046000041040c30c09d28c30c30c30e514700494723b1386c4e0431cf200210002408200000090490000000 := by decide +kernel
theorem a40 : Q 320 0x58fc0120000500507000064029f80002190403b6676270080a2804318b2e010080002c782002011482080000802462c3802c610400210602040092000000018657fc333fc6240000016c8000d01000840008107000001028000000018aee002106015bc103000002c6084180557043dfc1008045208200002030c567000b184182af8633820953c00010c5cc10c5cc0008218283068b9ed887887887886086432d81860000420c04000420c0042000002 := by decide +kernel
theorem a41 : Q 328 0x290661b088b1da2d22d22d174aa7614a3810b23a2c00c000400002d7800d63d16e3402c1a083e0820b5f81041046c30c0806906b06b1e8368098058418208c0b4f860c67069a4b3e0100804020d2290003588c87e865ed2184c860b21a0c1a412cfa04020822260d073a4263360d0daf00165c0058718afe00000001036db0007201a00000000040db6c000010c0080008600201c01128063040008418053f045208200002 := by decide +kernel
theorem a42 : Q 336 0x86080d90c0000008040840043019168b580000401c29a41a69a40229041a430c12983e825bf0434e8b09820b0506082df80004069411b0c00458c0000200000105b7001000540000002c23deb2fedc6e05e37109f02006400101d8008001d8618014066266fa4da49a4bac95ff804104c6000010408c7a0d60da0260161060e31820b6e0820820834820d0230b0f06d01300b083 := by decide +kernel
theorem a43 : Q 344 0x20bde080000231e8b704c2f1c1a1060000000043179c018bae10db200000004177c000175c203173c0200191629d800004010c000108003618b9e30a80810c1174a180000218010101d4d20d34d201a4104a60fa09a09cd161304160a0c00000000860101b218000000201038104106900805022263d05c706860260161060171c00001a5000030c00002000 := by decide +kernel
theorem a44 : Q 352 0x82102100230531e836809805841821000040008219174a18000001008104181d020200a62263d06d01300b08303004020bfe00000298f45b8d06805841820bfe0100002263d16e5a3874f8d1821f82080410412fb82082098e9041618000298f45a8b09874b82ef84180417dc003b03b0344f1b484f427f175f68f10dc1000000118f45b826178e0d083 := by decide +kernel
theorem a45 : Q 360 0x10647000080d28230d8008b1800004000060318fc00058c00060000040018bc1173040001040002000030c637000b18062f597820989c0000443043240008041a2e7b621e043c43043860f0430438086001861803178d00000008c3000008034040030fe186095c30c30c3061b0f2cbc30d65ec3c36965db61565eb270433179ba6008313818c3e0803185f00402014580400a81c80040100300005c983c0001079000e40000201008e76c301c8e79008608402080000118f45b8d00b0530547 := by decide +kernel
theorem a46 : Q 368 0x419fc000203087c0030a4600001000200ea69a6900d20c748a69a41a41a41a4104a609a0ad3c139a2c26082c1418a6933bd34ea70381c81a6904129826b04d04e68b09839b050608208201a41a5860820830140460d0734584c66c189c115e9d4e337999f038132fd2c3a4132bd20d20d2097de906961b0d86c33594d69efb1139cd69e13373654f41d20995d02011d820c11306839d21319b1a3044f070a69069a4c9f4d3480452290410c306260fa0991c110ba2c26082c141d20993d020804760c11306839d21319b1a30447 := by decide +kernel
theorem a47 : Q 376 0x136f820136b835b820d3e09a3e9a4cce0136780402293638348a4035f806b5bf9be891ed34d3416567418c6b7c00040208a40018ce014c7a2dc1300b06af0830753b0353e070076068898f41b404c02c20c104020d3e08069a4cbe0100804020d2290003594ec7e88fedb184cd05d8d060e1810697c30208347804319e906b1131e83680980584180800000a05124000204004101904a24009c881020820d0e08386186a414c1ac7a0da02601610601a69a69a690082080412983e8368267f4584c1058283 := by decide +kernel
theorem a48 : Q 384 0x31c9f000100822900000a63d16e09805838f8418381d4e181c0ec0d0531e836809871841800004000520000000206b1e8b71a0160c6e08be0820836f834822900804022263d06b06d01300b083a7020e2f8604319f020820834820d0530b0f06d01300b083c00a4020e1e0020100e29ef41b71c1f04f02f20c1d81bff606f7d818f600836b83b035868b8f4160b8098058418008c019bc020106ef008a418c000006e7032dff7a24fb71b8dc0bc83 := by decide +kernel
theorem a49 : Q 392 0x2080402083a78208201008050069041041ac1ac7a0da0d00b083000201063c0520100020000018d7bd12fdb8dc6e05e4182747040273700969c1c9c1081343d3499dc0275f00804527570691481c806b359be895ed34d34165774182083a7a041008040280348298358f41b404c02c20c107470691480402010531e8358368098058418148041c3c020100e29ef41b7337f04f02f20c1c0e1b039fe436041cdc1d81ac14c7a0b05c04c02c20c000100106ef14831800e5e00298f45b968e0d00b083 := by decide +kernel
theorem a50 : Q 400 0x41cfc10000000231e8b704c1dbc14c11dc020dde00200000010118f45b968e0160a608df81072f1480001a27bd06dc6e09e29e5ff8008318c002000016bc000635ef41b714f2d1f02f20c020c600040000118f45b8260a60161078000e3e00c001a50001b60000100430008000010767001000148000000081ac7a2dc6805831f8233804104c60001020463d05306d01300b083 := by decide +kernel
theorem a51 : Q 408 0x83bb841020021000840000006b1e8b71a016007e093e0e1b031e181041ddc1c0d62263d06d01300b083041c0a041a6200d3130e9618ec10468c3ec1cd161319b002f048f03018860000000338140007000040000107170010000000808c7a2dc68058298243820e1e010000020231e8b704c02c14c11fc104c600208010201ac7a0a60da026016106000cdf030006240c30c00002008600 := by decide +kernel
theorem a52 : Q 416 0x538c9e0d34d2787a41a6906904170b825305f609cd161304160a0c020efe104080104000008c7a2dc6805829825b80080003bf80531e8b71a0d00b0830718c1041dfc104114c1130531e836809805841821008200000463d16e3402c14c12bc10420420230531e83680980584182100000800104322e9430000002010000041ddc2081001080042000000358f45b8d00b004704a7 := by decide +kernel
theorem a53 : Q 424 0xc0840820f2ea0898298f41b404c02c20c0000000080d90c00000080400000082480002010410400496592091200415084041459e3e0008803380c01041006000348278748140820a4126838ed504102306839b2fcd19b05304c706904c9e90281052090ec76a820c02306839d21319b1a304bf14d264fc0004689e341d1e39e09ecde418148000140000200d13c682c7fc73cebc0bc83 := by decide +kernel
theorem a54 : Q 432 0xc000106432003801c80000000080733b618025900981b020004002082900004020400800516d99826243202048041dfc1002080000118f45b8d00b05305870718c1077f041041a41068298587836809805841a4820820924824104144100000846bd56a34d05c15a41041049241041051040000211af55a826682e14c083120080082c800000080100036d32800484001a4f2e80a691b02015418983e8368278f45bac1058283 := by decide +kernel
theorem a55 : Q 440 0x229008c0500800629ef41b71b8dc0bc8304f5e08041ddc100d349e1c0279f00804520d2290003594cdf44cf69a69a0b2cba0c1058cf4820f6e0820834820d0530b0f06d01300b083041ebc1008342c3c14c1b404c3abc3abc1c63041ddc104104520820d0b7f0b0f06d0eb00b083c0100020c6001e8298b72d1c1a0161078131e046041dfc1c00030c0a60d0683685a3805841827a7000140148079f001028236c3000325337d31dacad1d905b283 := by decide +kernel
theorem a56 : Q 448 0x61a51a00100764300000430020200080084010800000231e8b71a01600ae09de0838104c610008000040208898f41ac1b43ac02c20c10416bd0208208c30c80348298358f41b404c02c20c10416bd0208040201401a4105306b1e83683402c20e90082d7818102e041041081a41041a0d6161e0da1d6016106082303b3e18319c1a693278040201008348a4000d65321fa26fb486132182c868304138b8348201041edc1041069041a0a6161e0da0d00b083 := by decide +kernel
theorem a57 : Q 456 0x8107bf082080000f408c5b8d00b19302304107bf04100d1930b0f06d01300b083041c3c0202000010118f45b8260160a60a2e0020120014014007000ede01200008001801c4ec4ed81209081201079f0820404100000231e8b71a0160a60a0e0106ef08204040200000040463d16e5a3805829827f808000900041248000041001001059642a8912004091040083180400008c7a2dc1305300b083 := by decide +kernel
theorem a58 : Q 464 0x818fbe0000fae005dba080010202480000000410000020412480400010410400416590a92a80082cc4402000004082490000010400400416590a92a80082cc44010800004300104322e94300000020100083e780d070000a800001611ef597f6e3702f1b8a6e01071708204008200000040463d16e3402c14c14bc020f6e1040801040000463d16e3402c14c1f1c1031f1c00058c00caf001083012040092000000 := by decide +kernel
theorem a59 : Q 472 0x2082300418a022e60028828108b40e02e0690476015819760404010102800100008c7a2dc68341a05610410280000400118f45b8260d06815840108140001000463d16e098341a3c61040000081049201000041001001059642a091280082cc21101000200020a40000040801000a2db3302c4864042008020208000000463d16e3402c1f7c0ac20084100000008c7a2dc1300b07d7053 := by decide +kernel
theorem a60 : Q 480 0x49048242209249048208251040000b5e21ae7b2d94d3417056920903ffa09249048208251040000b4e21ae7b2d94d341705631ffd00085020000c6700463d16e0980583fb815a41048249041041441000063388239ecb65099a0b8ba74921da40a890ed02a20548a2618ee940967c191386c39ae1c266e6e0ac0180000c23ded36ee1e3f7e05e75b8380042a082b7704024380820021145ec0ca1145a3a9d4e218441d80db0181f9c0220028072c361b6184 := by decide +kernel
theorem a61 : Q 488 0x480f0820001847bd173dbb878178dde340bb41d203d86c389871534b0d8609af468b7da2ce68b7a3a2f368b35162b0200000020a4c000040b0100082db4b04c84010e42120186430d02972e4534b2f0c340a5cc8c01a74a5604ed2e989d63de3ccecb12a81866465460b214ec30d0624603ba753a92766762592dedb12920824104924824104144100002db88239ecb6534d05c158d060076300001a27bd1ddb8dc6e403e7584105b91028a2ec24905860a2492054502bb201e69644aed16995 := by decide +kernel
theorem a62 : Q 496 0x8340008040a4800000810820904536d2c1310c171c0808624030d876216061809861b6db6db6d63c39c16c43d80c378f30c13e103e061809861b6db6db6d63c39c16cc070020404020000008c7a2dc68058340ac18810410620444a16a8208118341cc7668cd8340ae171203e170b8a1712b48ec11d88c7668ece63be18ef363b3503fa3006080008080400010031af7a2f7b71b8178dc2b03040040b8080400010031af7a2efb71b8178dc2b := by decide +kernel
theorem a63 : Q 504 0x820080944000000231e8b704c1a105e0a6004010128800000018c0118f45b8261c6104e0560003120000400602000edb0c001000430020390010320dc00c80105e005dba0800004810020520000000000104e00000c28000206c36c00015000004020100000010520005005020800514db2e1e0589002084102080000102092402000082090414092cb2412540082cc4402000004082490000010410410496592092a00416622 := by decide +kernel
theorem a64 : Q 512 0x1048000081442b84920100005108e10420890532c82480102a120120000205109e124800000a20fc20041120a6590490020542412412485700042a13c248040001400040059641000009209242380021507e12000020500020812cb20950000020800001020924000004104104024b2c904890020b30844040008000829000001020040028b6ccc0b12004224820820924824104128820000108d7aad469a0b82b0020802004144000000231e8b71a0d083702b := by decide +kernel
theorem a65 : Q 520 0x40004000084081a90517b00801000000124000000800800a217c20101404b6ca20024024924877415410a86f49041090288211081243b40a095002006400036082002084010c00002090006000140105433818002802014082a2c1173005001c5cfc05c00028a00a286c09060000048320190024bba69004136d0042800012217d2490410812412082885f41209015051768763b0544004804904104124904820828820000108d7aad469a0b82b := by decide +kernel
theorem a66 : Q 528 0x241800204048300c8102015348020426d970eb3c10140a02489f4912e85912447a5dba150fea25dbaedcfcea22f3905d70e85140480080000400002888f00800618510001201248208409248208209240141051144151200240449208210249241048209208031090283b1d82a24800908249253209048245248887104104150cf10040320820a8b45830196205df0272208061801401054438008c0002b287f1d8ec40050062ebe1b0a8001248210409241082048200a10288a20a512002420 := by decide +kernel
theorem a67 : Q 536 0x9248208481445fa49248af090410510ee904803108141d8ec151240048411248208411249041042241006210283b1d82a20024804920821205116e9249229c20820a21bd20803108141d8ec151240048411209245f804808545b84900800028000800b2c82000022492482084092492412080a82482480a0c424414490ec760a89120049082249248af412085453a092482084822482082889f1d8ec1510012000c0600008644b80105861800000104920000004820bb7080a10402028096d94400400 := by decide +kernel
theorem a68 : Q 544 0x241041049241041051040000211a91ab504e66d3f8539299048209298208c3618a4180bee0017462b37ee61335d2e2a21c515a4104820924820820a20800018c483bc91cb4861321b4fe0ac08000000829000001021040028b6c7ef8244178e021c84224904820924820820a28800017bc489cf65b284cd05c158100000010ae85240000108288200145b69609105e38087210800b860050800372300284190041d8ec0a0a0003b6104d288800124100000820800100140020021b6512002420 := by decide +kernel
theorem a69 : Q 552 0x124000040824900000104920104925964920020b308449241041249048208251240000235af55a8d35c70569241041249041041449000008d6bd56a099ae3853010480100092400000082100096d944800908248208241253208242e1629060000a2314de4d35c62a2bc515c904104824a608242e1629060000ad1f14de4266b8c54538ba3030002006640030c28db00060124104104924120820a208000042352356a3666d3f82b := by decide +kernel
theorem a70 : Q 560 0x92410412051492082016212282016081448ba415c3c122053010e4289208241049241041051040000bfe268e7b2d9568e6ba7e0ac2092000020412480400012092010412596412480082cc2100900100010520000020580800516da0589002100080200414400000118f45b8d068467815808020251000000463d16e09834231c14c103233c00c80118e005dba080002040012052000000082480000810492010000517ce124820925964920020b3084 := by decide +kernel
theorem a71 : Q 568 0x410000082042ba1493400081082e0200105b6960995053020e42504006c0900c036120236c24c168b6c807db629edb010000080215d124c001021050040005b6960c8307c08024020001400147424800000820020020b6c90490020242080000c48000800c04036c300040010c0080e40012010004014742490000082080080092cb241240041508248249237c2048410a8d7092402010082800400596482000010186242c30c30c82c30c11242451049186144db1330 := by decide +kernel
theorem a72 : Q 576 0xc34a161461861905861853530986c30565e30d28ab27c4e826965db0b801068040201029200200108100200245b621c1310c10f93078120e4410000082042a37c29201000121051040020b6d2c122053020e42400031200000800c04036c3002002c60080720010000082042a35c29200000908280200105b6960910b1810721202400010042ba14930000420a00800416da582440a6041c8480000c48000100180801db61802980390200201c8002402000014742490000010412100092cb2412400815082 := by decide +kernel
theorem a73 : Q 584 0x61a3bc0031200100180806d860040058c0100e40020d00020a8d79200000908280200205b6960910b18107224005c000140300000001d8220028004c30c04151ae20824024000014800000029820004030c2612016235c40a20b4a9a39c2048820a8d7124800002420400800916da582440c5e041c8902924a64104820b4c104420a2016082448ba415c3c1220627020e44808c00806019000800147608800a00c61fc30c20121a060001400281806400040222c117300018c2f86180424 := by decide +kernel
theorem a74 : Q 592 0x10414088141130e0ec104caf011a306839a2c260d06815a490ed20544876815102a45130c774a04c9e0cd1c7dc39ae1c266e6e0ae492532082412292410411082c42402c02c8a22e90570f0488191c08391044820844124104105104000109139ecb6534d05c15a4904108124920820824821108141d8ec1412400415084104100805020820a8e70a48040004841448200205b696091031f8107224c00020189000100180806d860040058c0080e401041023bc082082a39e48040004841448200205b696091031b8107224 := by decide +kernel
theorem a75 : Q 600 0x24824125e924120820944100003bb886b9ecb6534d05c15c9253208241229241041041469e2090410545d20c122067f020e44112492052914490ed205440a5228924e91fa502677062dfe1b0e669a6e6e0ad24902a2492a815102a44942d5a5020a11a351cd04cdcdcd18ed249071da1da1da1da0502876a940b8ee94d0761d28cdf4adfe97dd273a4da4d373748ad2492051fea24876902a20529144917487d2813338316ff1f70e669a6e6e0ac10520e8ff50104150489a0e3b04104cbe08d187d8399a1319b08f702b49243b48143b40a8815228901e3ba50265f0608e3ee1ccd099b9b9e3 := by decide +kernel
theorem a76 : Q 608 0x30d31e0018d000000206db002009870004bf81864bba5bd2ce0031c093f00d4af820a3dc000010200307c10040b6db58f10c1abc09c8b1889574a7a41048441249041041441000035389139ecb6534d05c158106800102820b24000102102004102102db4b1098862c6391010c48920904a3a49048208251040000d3e21ae7b2d94d34173c63251d00428100000c6700463d16e09805849f8f18106800105067c9000040840801040840b6d2c426998b18e440c071925e8200850200000c6008c7a2dc1300b093702b := by decide +kernel
theorem a77 : Q 616 0x24824134e8249241048251040000d9e21ae7b2d94d3417056920904cfa092490482081410000363886b9ec62bca69a0b82b030091701040208000635ef479f6e3702f1b85600d334320121e1048008000035fe35ef478f6e371b9aff85606080094700808408000034f806b1e8b71a01612ee0569070340352b6cb6db6c2ed987e8efed619ac335860b61a5bd862b04147f809a70040000533e20201406cb699ec0d6e0265c726fa3b7b4d34d05a63d2ce0e7158c997c010082290014c7a2dc1300b0987083 := by decide +kernel
theorem a78 : Q 624 0x492680010082c900000105d5840082082eda091038381072208904120824920904104a2080001bfc411cf65b284cd05c158c9b708200841451000006f70018c0118f45b8260d09cf02b4920926bd04124904104145100004e388239ecb6509a6fd7ff0569208241049248241048288200006ef10473d96cab47341705630a80c1861240200200000dcfa27bd45db8dc13cd7fc2b4904820904824220904a2080001b7c4f61ae5b29a682e0ad24126dd35e8249241208209451000036b886b9ec60bca69a0b82b := by decide +kernel
theorem a79 : Q 632 0x1069534ef80208041648000008100200205b69a5881c7c09c88244a7a4820844920904104a208000210d73d96ca69a0b8d2f0000008019b0c001c8000e77bad619b81793af85791de1869d7000c001850002061b600060f800080402248209041249209041051040000e2e208e7b2d94d34170561040141488000319c0118f45b8260d06815a41048249041041441000063388239ecb65099a0b9e348209041249041041441000038788239ecb65099a0b82b := by decide +kernel
theorem a80 : Q 640 0x804100428100000231e8b704c02c27dc14c08000040a0428524000102102004102082db4b109891631c88086120200001029e30850678524000102102004102082db4b109951631c88180e920904104824220904a2080001d1c4f61ae5b29a682e0ac64f3808020251000039f80008c7a2dc130684f7815a482413ce8249241208209451000039b886b9ec60bca69a0b82b185406148490002000072fd13de836e3704f35ff0ae48040040009041101b0d33d01c9c083917d16d319a682c54ef8a2b := by decide +kernel
theorem a81 : Q 648 0x1241209088249241048251040000ebe21ae7b2d94d341705692090484412492090410282000075710d73d8c5794d341705600c1040249c041008200018d7bd1efdb8dc0bc6e158032430091f08240040000738d7bd1ebdb8dc6e370ac0c00080110400040420400001d3c0358f45b8d00b09ff02b030193fe0021009f7001a060000418c00044102103100000020300480058004820410000020800a8200416db6671200483222482412110492482410412882000074f10d73d96ca69a0b9e3 := by decide +kernel
theorem a82 : Q 656 0x20100020a02894f920000142004028136d28aec12035aa000800000a05019e92000080410010010596482480102a240000126e00006140008186d80002a00020100892090507a09249048208251040000ece21ae7b2d94d34170563283d00085020000c6700463d16e098058503815e0000140e30000c28001030db0002a00020100802490000014092400000502004102996412400415084192c124020020000344f7a8bb71b8278dc2b := by decide +kernel
theorem a83 : Q 664 0x400000502890000402080082082cb24124008151224104220924104104a208000181c489cf65b29a682e78c0480400a040920000804100104125964824a80105984809200008021429200000841420040020b6d2c122053010e421000004f78000030a00040d86d803b78048000100804104100805020810a14934000084142c040020b6d28b04ca0298083dbc2120100940104010a149000001020040020b6d04c48298087210900c28000a0402818600008088b0418c0080d2e130000a28028a1b := by decide +kernel
theorem a84 : Q 672 0x124902a2492a902a205489285ab4a04142346a39a34dcdc15a49255205249540a8815224a16ad2810508d1a8e68266e6e2e9c20920000004924820855d8400400596410010000400000410490000402080080092cb24124008151204020000028144800020104004104165920920040a890248208209241041051040000512273d96caeb2182e78d208211049208208251040000c0e244e7b2d94d3417056024900000124800000a2ec2002082996412400815104 := by decide +kernel
theorem a85 : Q 680 0x924000000800800a0402028096d9040040049243b48143b4815102a451285c774a04f0e0c11c66fc39ad3d69e6e6e0ac106204110282285c541408118341cc7668341a0560831022050450b8a8281023068398ec260d068d18106800102810a149000040840801040820b6d2c42642c6391010c24041a00040a2e9c2141de149000040840801040820b6d2c4265458c72206038082400020412480400402080080082cb2412400408610892410482490482082882000077f10473d96ca69a0b82b := by decide +kernel
theorem a86 : Q 688 0x29a69a52a5534c54a0554a954ab4b41c760822304d04e60f0cdcd82a1f04d06904cbe9028105209341c76a8208118341cd97e1319b1a30a2792482082453c610a0ff8a9820910910805824414481fa4150fc4252a8d18e4406aa8151240a89240a91250b56940828d423473469b9b82b5502a24815124815224a16ad281051a8468e68266e6e68c0492000002092410000a028bb082080092cb20920040488224920544925520544955224a16ad2810508d1a8e6968e6e6e68d24902a2492a814a205489285ab4a04142346a39a099b9b9a3 := by decide +kernel
theorem a87 : Q 696 0x24920821204924924820905120904141da0504950020a842492082090415d8a490410410510482082a2e90609103c781072208924815124814a24aa91250b56940828468d473469b9b82b85c4a1785c2e17142d42e25691d823b118ecd1d9cc7668ef363b3422e2ba69a694a954d34c54a0554a954ab4b41c760822304d04e609a6e6c108782682a204106282409585aa0820460d0731d9a0d06815a49205449255205440a91250b56940828468d473469b9b85305440820a8240a16a820820460d0731d84c1a0d1a3 := by decide +kernel
theorem a88 : Q 704 0x924104124904104145100003cb886b9ecb65759a0b82bc12c01881412008542a0209028763b541481806000000410380001204080201002056d89d89c4804848122640208000200041000a008080002015002000080c020861da1d804008000201501249041090249248241041419f84824105076814124004150844100020860020861da1804000100a80924104240924920820828327082410507681412400415084 := by decide +kernel
theorem a89 : Q 712 0x9208241248209051040000f3e208e7b2d94d3417056080ac416c902824011840104814954a4001180044000998c010a8012012400000008048005800482041000002080201002056db6589002420804000002810a14900004010400802082db4b02c481c8815092492082120492492482082892412082890ed0282480082a10802010020010492000002082080092cb2091200415084010000020412480002010410400496592091200415084 := by decide +kernel
theorem a90 : Q 720 0x34cd01d8412010000c23ded36e371b9aff856004084148800003db80231e8b71a0d06815a48209049209041051040000f6e208e7b2d94d34173c69041048208209051040000f5e27b0472d94d341705606497a0080a0400001dfc0118f45b8d00b0a3702b1925e000408800000685878b73ac02c28bc0ac049b8ca37002006517e0002020620000000924120824820904124144100003d389ec35cb655a39a0b82b := by decide +kernel
theorem a91 : Q 728 0x20004002082900004020400800416d9982640080908200009370080b0022d8000840011040c4000000100a2fc01200143248102070000020401063040102d99db13990c864464122321b48208209249048208288200002886b9ecb65759a0b9e30100820080a04000008c7a2dc680585238158402080214080000118f45b826016147e0a6081948e000147e005dba08018001020205200000001285c04104000308f7a3e7b71b8178dc2b := by decide +kernel
theorem a92 : Q 736 0x124902a2492a90292aa44942d5a5020a11a351cd2d1cdcdcd1804299c20810100000231e8b72d1c02c14c297c4100000814f1842a95c29268001050de020910416da5884ca8298e44068100000810428524000102102004102082db4b109891631c883909241048249041041441000063388239ecb65099a0b9e30200001029e30855278524000102102004122082db4b109951631c88180e04020004010a14900000820a00800416da091029808721081040000050280f7490080080410410010596482480102a24 := by decide +kernel
theorem a93 : Q 744 0x40208020251000000463d16e0983429dc14c10329fc00c8014ee005dba0800080020400a24000000040000205021429260008141050b01040820b6d2c42642c6391010c24904120924104120a208000319c411cf65b2ad1cd05cf18100000814f1842a9bc29260008144988286c2c04122082db4b109951631c88180e92482084812492492082414482410507681412540082a108208000040a06c215d0a49a00040a082e020810416da5884ca8298e440f6f09248209049209041441000053388239ecb655a39a0b9e3 := by decide +kernel
theorem a94 : Q 752 0x24820824820824144100003df88239ecb6534d05c697812000080215d0a4980002420a00802082db4b048814c0839090412490000010492490409080a100100125964124008151040824900001028920100005151e10410014cb20920040a88204124800008144900000145438400410532c82480102a2089049254784150821550e124800008140020025964120000004120b0820430a1610400921228110642aed2db25b00804100400828800000231e8b71a0d0a7f02b := by decide +kernel
theorem a95 : Q 760 0x100000204124800000820020020b2c854954004166224820820924820820a20800004235eab504cd05c298180000083b1a0c267f933c20415138000b18082000200416dac7b58f2a073c89c8b1d8c0170000a1081018000508408061820c610141401ccffd2817389c61278d24902fd2082082492492082082a90553a4120a2092002a00030c861a052f8f231821c534a87f0c340a549e94600d3a52a549e0aed2e995d63de3d2ecaaa06192a07f0b2a304266aaaae4161861905852aa1953f96565d95cae5b01000000a3b1c20a48000200820040028b6d2c0b2b152e391c8e79 := by decide +kernel
theorem a96 : Q 768 0x4000002082900004010400800516d998162606c32190812ca41041049241041051040000211af55a826682e14c04800008144278492000002883f0801044829964124008150900820080944000000231e8b704c1a156e0a6020000040824900000104120828125964824a80105988920824104924820820a208000319c411cf65b284cd05cf184010814000100008c7a2dc130683478c20084100000008c7a2dc1300b0aaf053 := by decide +kernel
theorem a97 : Q 776 0x12492082120492490410414193a4104824121da0504900105421124104824904820828820000ac710473d96ca69a0b9e3082050522000018ce008c7a2dc130683478c02158e104080104000008c7a2dc6805829855fd2082158e08041041a41068298587836809805841820655f800028f800841809020049000000010400002053c610a14f0a48040040840841040820b6d2c4265414c7220340000f18c147000000004000db61801c81001630390200c07 := by decide +kernel
theorem a98 : Q 784 0x4904120824924120820a2080001f3c411cf65b29a682e0ac0d280290010001847bd06dc6e6bfe0bbe340401010280002000118f45b8d068340ac04010104000000231e8b71a016159e0561040000081049201000041041001059642a4aa0020b3110082000082180010410ed0c0200008054010400002053c610a0f70a48040040840841040820b6d2c4265414c7220342400000c000000008001b6c300040058c0e408010c0 := by decide +kernel
theorem a99 : R 792 4 0x30048000082070000240410009040082db6c4e240242409112492082120492490482082833f48241208243b40a0920020a842001004008251000000463d16e341a15ae056924904109024924824104145f3a492439412490ed029240040d084 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (s a3) (A (s a4) (s a5)))) (A (A (s a6) (A (s a7) (s a8))) (A (s a9) (A (s a10) (s a11))))) (A (A (A (s a12) (A (s a13) (s a14))) (A (s a15) (A (s a16) (s a17)))) (A (A (s a18) (A (s a19) (s a20))) (A (A (s a21) (s a22)) (A (s a23) (s a24)))))) (A (A (A (A (s a25) (A (s a26) (s a27))) (A (s a28) (A (s a29) (s a30)))) (A (A (s a31) (A (s a32) (s a33))) (A (s a34) (A (s a35) (s a36))))) (A (A (A (s a37) (A (s a38) (s a39))) (A (s a40) (A (s a41) (s a42)))) (A (A (s a43) (A (s a44) (s a45))) (A (A (s a46) (s a47)) (A (s a48) (s a49))))))) (A (A (A (A (A (s a50) (A (s a51) (s a52))) (A (s a53) (A (s a54) (s a55)))) (A (A (s a56) (A (s a57) (s a58))) (A (s a59) (A (s a60) (s a61))))) (A (A (A (s a62) (A (s a63) (s a64))) (A (s a65) (A (s a66) (s a67)))) (A (A (s a68) (A (s a69) (s a70))) (A (A (s a71) (s a72)) (A (s a73) (s a74)))))) (A (A (A (A (s a75) (A (s a76) (s a77))) (A (s a78) (A (s a79) (s a80)))) (A (A (s a81) (A (s a82) (s a83))) (A (s a84) (A (s a85) (s a86))))) (A (A (A (s a87) (A (s a88) (s a89))) (A (s a90) (A (s a91) (s a92)))) (A (A (s a93) (A (s a94) (s a95))) (A (A (s a96) (s a97)) (A (s a98) (s a99))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk B p11u2d3 p11u2d4 796 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem a0 : Q 0 0x20804000002082924d88820a02f124004144020400800516d93702cac00b8e47239e40030c30a26063c8880009f0c30a26158c8898082e18508a2e80d101e1406480d118501a28c6f2391c4e4492de14577224aaf22896c03ebb0d96f42e1b7732ee86e1861855601725c30c31b85d8557092f970aacb60061803c0c481301b82e0323120683c01a5000158c0070000000000069b0c014c01c810000381911909864432061890b0d96f18909bc320b0c48c48b9a24848a289231289389271389c4e2432c8020040200801008800201c06460980d882111890426c0700608018053007204000830c88189820c48189c19189c19000830af0041a34b300402038030400c0298039020006189130c48c48640c312261910ce1a5130c3122e68922228a248c4a24e249c9e271389c48659 := by decide +kernel
theorem a1 : Q 8 0x6106440c48189c19185820c4e0c8006027e10020dc011002030407480181c81c800d000c30c48033e205fc28980ae2c60013f0c30a2624bd8a204709bc30d88470a263426c0603d882407880f1d880f1c4ec71cbbec65c87ec70a4bb85c4961369bd8e2001861890ce144c48640c30d8a20470ce144c30d8821e144c48b9a28a2482512512712893892713890cb38924d904d2a603f1012208280dc4105742893124000002996f0829201001004144980200145b6960595801f1c8e473c88248262440285036040008280840a40001008100200145b6260989999704824124a492d50b240da490a85cb7a8ea85de5a48a1547542ef2c944aed47542ef2c92492d96e49249041044145241041205108241028a4225900b201640857629b301d20bce054ab211c8e473cc92492410411051524c80990415d90215d8a4324120820b96f81452110009e0814403a4179c0a95642391c8e79 := by decide +kernel
theorem a2 : Q 16 0x2b0aa4aa5b2615436492d94c96d555504baa4aa5b2559552552552d90d54a924939b7d5924c6d12ab2494924bb4935412e996924a1555862b333e942a1554492b0ab0c25ab0c25a8715718563890c11e4b24924924ba4a4c966773bc592536492d370e2c928a31b4497518494492615592ab26155f2c955924aac92556496c00c30438c06cd380c8c48106240b1800003b8020c06f000000000806db0c072072003401fc33890ce6495582412090c92001df004800408320564d070000810641a000440506418f6cce6433990cc0d86432c8824826244048820a4b0a06c415d0a16c090024014082e4c210286c8000204204008204105b6662132a190c8819000de064461910ce820186180ae30a162426f0c30c2858917345144908928ac4a24e249c4e2432c9b8924d00022004000880100110400e180d88211185820c482136030407480181c81c800d := by decide +kernel
theorem a3 : Q 24 0x534d34d24d32d2a906906528154d38cb4d20d20ca502f3a69a41a5e60ca5034ab4e34a20a34a6c19892e948c20934ab2ecc074bcc194aa039dd2d305e603a55573399a6979d3a9581c0cc815a97993abcc80c9d8830977296105e6492f334e32d33034833915e40bce979d34820cfa4194a79c20d2a80e979832954073ba5a60bcc074aaa8644a06190c340b214bce9c76219c9bc4961330e4d924b12d34e1912726c2c9b18034e94ac15d937a65726f26f26f65559652592576c92c92eb24aed979bcf19494de32c24ca0c77992f325e7092492c92612726493a924c308208208373051608241640a0c1730410419e0820304220a6c0a0c00c704104064a20505100a20301a20904944961105101a2034406880c0a4ba0a2896c120a24aac14515550ae55505f84486f2aa82dc13890ae56a60af0a8555c325414e165460834d5555c82c15c30c82c29550c08fcb2b2ecae572d942814ea149326154b71b6ceed6a976925da49aa895125da8495124496c9863a4c6d3a8364924e6dd124a4d270827f1ee5b55a4f56938618616dc21bd6185b79e7d576ab84979d78556ab := by decide +kernel
theorem a4 : Q 32 0x11c242d16033407840180c06030188038030180c0603c03c1116680301e203c880d12407936082030180c06030180c060301cec063901840301843f60188c3c03c03449c03449018445803803449d9901a24ecc80f010060315e0180c073b0188030180c06082030180c06030180c060301cec063901840301841f6472391c88ba224e449cc80c0603c8e445d0068e651c0301a2280e00f22480e768924a24a28928928928a24a24a24939344944915d449255799648611725924924b6496c92496421e107c592721e9b8494de2c928930a30a2892892ab2612495592ab2495592ab2556ab25564d2f30ce96a60ff04e244ba53183dc26437a524962512cb86430d029457918c1be29a5e784b86814a93d28c01a74a560aed2e995dc37c2bd2ecaaab5493a4ecd98c86dd8bb19835d2492ec946315a8bb492eee6895116c9241df092d92f6af1d59b72498bb249cdb96c4a2545104e24907382712492c2243789249609030cc8cc93990b3229d861a059918028e88ac09d89d31389c4e276249481be925dea0d744b31b6c86d2489463cb7a8bb495cd12a28494bb8ea849262ec92755e5b := by decide +kernel
theorem a5 : Q 40 0x1209fa4eab0a84b4b548b6a14955144976a154b6a18ea49a7506d55144435652da21f2924925da4836924114844924920820a049249041040948129048288248004801245b4934955124942aa8a12d28542ac2a18ea866aa15545126d596149be401049000040801049000a001110122082ba148441401048849361323918004112184dc93192492492e921b2599dcef16494d92ea6e1c5925145175175184944955924ba4c24aac92556492e925b01ecc3097e4764491a661849c6672248cb3d80c30af00c23e00780d30c04c30db6db6db6e1be1ce0b608b8824826244048820a4b0a06c415d0a16c0831200a040840a4000102102004102082db131098904824404ec11f47228e47222e88a3990180c0791c88b900f2df912726d1c0301a2280d239124073b45128928a24a24a28a24a24a24a24a24c75124955e659 := by decide +kernel
theorem a6 : Q 48 0x208048000040820a493122014410574290882ba148649a00041456108148441040820b6d2c4265414c7220340005c30000a2014404602814402898c63002802b22b100a20a680c060100cf100a0b2f709f0af009f1a05d28174a30c30c30318186970c30c28d861a9046a40c05031c05026028136db697669ecb6c44100900000810414920944048820a4b0a4220ae8521920940140828ac2102908020810416d9371099509b1c8813600186005100a00a2002e1801440c89808280051050b380c060504900c7005051c43d91c8817120515dd29215f1200209000008104149000040a4220ae8524825100a208292c285b105742908820810916da5884ca8c98e44068006189185131219c48640c31230a2615867120dc30985132211c4845144944944944904e251271389261c48aee27124aaf12496f122bb892556920aba483692412a14f485cd20a051d24924827e90410412492490482082a9009ba4120a2092002a00 := by decide +kernel
theorem a7 : Q 56 0x51791591592d8a88b927645e45645445445645d1fa28a2e8a88a8a28811d14514511750d8a4b7796922da0da41b5544928542a14aa8a68fd2b0a8676ab50c7542aa816751433b55e70ab9f200186244c31231219030c489851910ce1a5130c3122e68922228a248c4a24e249c98989c4e2457432cc8269530bf8809104142ee04000020505610a16f0a48000204204008204105b6962132a2c63910683c20905bc0480400102482082028410b96f4900004104100100125964824a80104d84a49249041048828a4924923a20824424420904149710514844b2016410525c5210857629b301d20bce21295414c722036492482082441452476530412290882bb14920904105158805824414403a4179c4252a8c98e4406a49242c922492150a1b2da42a1544bb2512a224984c861 := by decide +kernel
theorem a8 : Q 64 0x492130582bb057606e4960b052dc84982c160aec84924925c15d261272648ae92ab90c3209a54c32e202441050c788248000041021446149008001420040028b6d2c132a326020684841241312208292c4105742868100020a20102900000a100200145b66609890c8101212484692d50b24492150a9215451d50ba1872512bb51d50924c74955c0d86e492490410481452410402c4209040a290896402c8058a16c215d8a4203a4179c1295464c040d89492492410412051524c809900b24904820162100b040a201d20bce094aa3260206c480030c00a2014014403010508898600510002888820504904802824e27017122ba05c4925b028aee249c8789041008000040105249b11041496248008281420040028b6c9b8265426c0813612 := by decide +kernel
theorem a9 : Q 72 0x12492c160aec158a1df86c98cc60a4b908a4b90cb058292e422eb21c71c4972114978c38aae5158a02fc4d90c2208040000204105249b1104143ae148640041440840801040828b6c9b884ca84d8e4409b0900060001441506051435e2002e0001441747e0564b626000144028805118608144028805059605d28174a05dc17028ae81450bb89048209209a54c39e202441050bb8503620ae8512620920825100a2082a0c282b1050d3850d920000810810020810816da5884d3300671c880d924a9871e06fe0a1b782b1434f0d9033f2c160a4b9b314973672c160a4b82b14d9b3c71c497321e292f1c87e205f9721e292f1340140c28000ac86bc41041434e00b80010a05130000a101420288030418c2028405071c057d28174a05d88904868006000142020a19f028808c00a10a1b02a25b1300c8102028028803044080a00a0b2f013f2180b8d124200186244c34a39d28e40c34a261469473a51ce1a5130d28e74a39a7110060307118e969c74a292f62496f4a2ba3990ec71cbbec74bb194d := by decide +kernel
theorem a10 : Q 80 0x240040040820a08008108101a00630204104208109161a5145610815908298e4406ec0e06694e1832f0ac2c68208334180b8639518e54180ca700463950b2b4e34923114960ab21188ae82ac84078d20e20aa31a55188c462314924bb493543de996924a150a855562b214a150aaa24958558612d586424bc55c6158e200a06146005105742220180428140144c30028400144441028281200a093b0171205c48163b8924b624904d1e61e71041496140d882ba142d81000008104148000204204008204105b6962132a0a639101a1040240200081249241042877c20a3a128520021420104a10020024b2c9049500209b09492492082091051492490410488488412091051096402c820a4b8a4210aec52101d20bce21295414c72203441008000040820a493622082875c290c800828810810020910416d9371099509b1c8813612 := by decide +kernel
theorem a11 : Q 88 0x9249242174824209124902520857520a3a92852412082172de824942101504124a101a052092a00427712000106180620832383231386200820c2bc0113bd061600402031480c100300a600068100e4040732492490410488294932046402c52192090410515c42290880582442201d224425220e441129249248208240a2a4990132016290c9048201621229088058220a201d20bce094aa0a60206c4a490982c15d82bb03724b058296e422bb2177964c160b2115d90924924b82ba4c2494c915d25572184400402402810282b0850ff840412400408408098002041042996510780440828b0d28a2b0840ac0f78298e4406882482695310788091041440e140d882ba14498820d190008141584287dc2920100102102004102082db4b109950531c880d0100920ff848241f7c241c80925864220aa0905861105406814224ae142c85cb78514742aa1da2d88e79 := by decide +kernel
theorem a12 : Q 96 0x11f81911909851910c8186242c365bc62426f0d28586189173449091452248c4a24e244d89c4c7432ca416f496a8542ba3349215451242a8a22512bb51124c2606c36209209aa620244105298503620ae85126209009401040a0ac21446e149000040840841040828b6d2c4265414c722035249249211b8484122490410482482090412412405480a9051d4908bc06814824a80109dc4801048000040820841240040204205249b110414961484415d0a42009040840b6c9b884ca84d8e4409b4924924920544924924815144924815529128902a25120554a44a29b34806ad2aa0414916d24d2554492854296cd5514d9a50a85585431d50cd9eaaa8a6cd26d59766937cc91d92494c822782082887e212286c924820824505610a2178a9904122122100b048828807482f3884a550531c880d := by decide +kernel
theorem a13 : Q 104 0x228a2b718015915784050850b7802e028005080a101460001420284000c1063080a0a00ec9e940b800e3090569049215384090821453e10492082080a20814cb7a480400402080080092cb2412540082cc249214b8a3c50e84fe8513b89bc4ce9210ba5a8a8575411a48542a8823e8c60df5101be5823f86e5bd241ff49097f512b8a85cb7a9aa492d7142a8a1450ba8cc1aea287545183397b8a1d73ae8a3354616cb620520589080a201200481050285200008040801000a2db3304c4802024252488c6435f05824f1648cc460b0588c47670519c162288a88a88aebb1d7796104848e10480400102482082028410b96f09240201041051d0020024b2c9049500209b09248b6836976958544928542942aa8a256150cee36a18ea0daaa18a18a19daaf3855cf9 := by decide +kernel
theorem a14 : Q 112 0x208208000040820a49354c4048820a2cf0a4220ae8512724020140828ac2102893004102082db4b109951b771c883b4fb2391d11274451c09399049ccd34d32e449d01c0d4f2a0939547224d301a4127220ac8a28920924839d12412512498da24a24824924b4498ab04915d449255689289209289220920989100a140d8100020a02102900004020400800416d89826240244048484104100000814d9b842893c2904d531012208285dc290882ba1449c90080082e8fc2102893004102082db4b109951b771c883b4e048209097008001021029200008140d882ba14920944028820a4b0a06c415d0a42008204205b69621334c01fc7220340032230985131219c48640c30c28985619c48370c28c2898908e24228a289289289209c4a24e27124c38915dc4e24955e2492de24577124aad2123a4b542c83381b492150b96f51d50a42a15475424a2576a3aa12498e92ab81b0d8909620d20b1c0020a2bf0840a1a24106800105123c900800810810020810816da5884cd300771c880d := by decide +kernel
theorem a15 : Q 120 0x209200201021021049000040840a49312208292c285b1057429b30048204205b64621322110888110208240200040820a4800020420524825100a208292c281b085742908820810516da5884ca8298e44068006446130a262433890c8186146144c2b0ce241b86130a2644238908a24a289289289209c4a24e24929e27138924dc48aee2492de2457712496e490925c160b0362bb03724b05828ae0aec84982c16422bb2124927570574984924b62ba4aae06c362474412090000081415842897c2924d2a620f101220828b9c290882ba1449c9269288091041456142d882ba1449e020810416da5884ca8298e4406c25c90982c15d81b74562ba3312bc0dc95316fc260a2d781b15d893260b057616c57616c9249d5c5d8ae939b724a6496c574937607031125e830151c09cc827320820cd0078602bcc8272cc180c180209c8827228928920914960931560915d0498ab44945124907782482512498d824929824120924d4924bbd73ae8364b31985b4bb492ed24fa68951285424a8a224b64c31d25570b6e92493aaf4494c9 := by decide +kernel
theorem a16 : Q 128 0x6184c289890ce243206184c28985619c4859e1851851310c10f122e68a289289289209c4a24e271389c4e249e2fe2492de24577124f67e4134a98c3c40307104145ee1449892000010282b08513b85240200204204008204105b6962132a0a639101a12000c00028828afc0a20a4b02b226f100170000a20144028980005100a2014461820c62031880506a7b34fa5c4e940bb82e2449c924b0582bb0561b7158a29f157899e1b2087e582c14971262863e24e582c14972114d8147093d4cc60f7908a6d4c15f9a7e2fca2b1406fc173624d27209a54c5fe2024410517b85036248000040a65bc21448e14900800810810020810416da5884ca8c98e440684a490982c15d81b15d81b92582c14972115d90930582bb2115d90924924b908ae930939324b62ba4aae06c362082092000081041492679880910414961484415d0a4324825100a20828ac290882ba148401040820b6d2c4265414c722036490982c15d81b15d81b91e709828bbe422bb21260b057616c57616c9249d5c84574984929925b15d24d := by decide +kernel
theorem a17 : Q 136 0x482490d3c20430821468e1051d0924c24900001020924d24020000820020924965920920020b3102902c484051048e8503604800828020520000020400824914db1302880101200186005100028806010a00144c300284050288280c1028282200a09d80b911322058ee4512dc9249241041220a29249248e88209109108241220a212c80590414971484215d8a6cc07482f3884a550531c880d90403171041461e14498828bfc2893124000020505610a2970a48040040840841040820b6d2c4265414c7220374d4ea65d292740702cbd3382b050a28fd33a6994cba4a65d2a6e8381a9e541a9e569974a65a603482cbca82b2ac3097d35306a66307fd2ac15835314da55a982dd864d2f306a66307bd2ac841a98aed2ad4c67ec329d3d306a6c33608e492c160b9382b1638ac51538adc50f0d9044f2c16f8b0515c498a197893960b0529c158a6c0a78cdc65e63193c158a6d4c63e08729ca2b1407e00f3400c318b8020c30701918901660000002b184fe00000000100036d8600000a60720400d := by decide +kernel
theorem a18 : Q 144 0x12818642618624322512e946960dfc2c37230c82c25c0732d2f30807482313493918ee2543a5972389c4e25249216491d41b4b548542a8ea852453a2a7542ea29151d50a28c75155c74575249243774810d20851b7a41475249349241082409249239848208248209209243b40a092a004224924904208124924b54920851b3a4920821420920824824900d02824a8010800180005020828d7c0a20028a73c00085028986140a0014215d105018231600a10141c70d5f09a5028140b1d028a68006186063d02c4824039e1861ab8d02c884de19108e1910917422880c06034400d101ac480c9c8a389c4a2ee263b8946f6020824120b0c220a84ad092090586318482c2f3b909a7ac8250aa079080603044491c2a5b6452391d280110ce19058618904869869e1910b0c334c4ef1211c2925b0917712122ee24220344201a203018c48270b91c8c77228b791d918ee471391 := by decide +kernel
theorem a19 : Q 152 0x5a343f8618109c83e417d062078345a0e640739e1860a5c3c71f78edc1bad13bd6839e9d81ffe9d81cf80c07871e006f301e3463b4b2e1abe376147efaec71bb1c68000210005a03203180c3f70310c1068186946801c30c0688201d286000000402db0030c36b76c08fbc01874e03c03c03c00628d063980c198601edb6db6d84c26130800f9c0c30c07bfa05890c81eb839e1e78c30f1c77e3b71a0586073c340872fa834e6030180c70e006f301ac480c9d2cb91c4e2713898ee266a0000840102dc301875e06882001cc0430e9f0c301a208074a008000002010008619c30c0c7a0580b433861873e340b0e5c00d108e24238908e2490180c068801a2035813914723b13b131dc880f58e03451793745e63d145a28b4598d17186032512407680ce6030180c06031c780c07006031c380cd01a2034406880d101a2034406880d23a80c06880c069101920324060345101a2034406034517406480d101933501a200944b8642618694722512c39e184b84d28a37f1ce65897279ea14aeeb44b8c625d28403a411a518e174b85c8e963b9a6a1d2ed2e374ba5 := by decide +kernel
theorem a20 : Q 160 0x2457c098f0a8b31a244fc340ce1410488e098f0a08786130670a0db8e630040207be09a190726e1904c61904c68b45a2d16190590630630c831a49249d4906d24822901640a3a920da492482405424092492082082482480a90890ed0282480082a108004433911860ce8101861881e340b121378618681065945144908928ac4827124e271389c4926e263b899a80002100405980861eb8386180d10586180d1040834074a008000002010000c10c03032206440d104310fc05981880e10041b86180d10403a500400000100b6180830d81cc0d06c3cf003d8073b19101e01e80383201d2b00f0d871e26802d890086fb6db68b44000084001680c80c0c3f7032208340180401c30c0688201d286000000402db0c310bc0c36c73180c2e0477e007807b00e76350f00e76322006c8c280c6003070db6d2edb63b1a34185d89d8dc05c05 := by decide +kernel
theorem a21 : Q 168 0x924922578483792a4a70b12145093e1049249224b85860824924890e160ae1002aa0505154b11dd28a11bd2db2d942892ea141b49eb5c98516e36d6ed6a976925da49aa8951125b41b0d92a24892da863aa369d4bb24925124a4d270923f1ee5b55a4f56938527ad78616dc3aeb0c2dbcf3ebaaae125c2ab55a49a243a4976926aa65a4942a15615618ab50cccfa8558542aa8925615618ab50c25a87157158e25b49e3dc8ff8f72deaf761bcf7c30c30e4be1d6186155c399f8557092e155aac8647724c64924924ba4a4c966773bc5925364aad370e2ca28a25b45175184944926125564c24924924aac92d96c8debb0de6dc37abccbba1b86186155c24b86185d85d8557092e15596c0b406474fc8ce30188be0621a0862180680002088e1040000e600430f9c1c30c06882d63d286000000402 := by decide +kernel
theorem a22 : Q 176 0x68b0077493fc064f701e0180c06730007480e927380c06030180c00d9003140603a406f30180d10006030180c0603a4060301d20379ea4401e94060501814060301d2480c073b018ec9de031d8ec763b1d8ec51daa5174923b6406d301b4c06d30180c060314068064e70180c060301b4c06280d34f5a406039db4c06b90180e92406480c074a2032697980e5a498e80c9e557492032649036cb82c15d81b164b64b88b05d2bc84588aed1163688aeba2c7514518dc85188aad12da288aea30820e2c104c60824df051608209ae082099e81408b9806504104104104406600820e2c104205023174820804205011028140edac7a4034e8b6081081041d13837307904021107162020c60ca0e2c1c5c6d82080402a0c58adb05e60e2c19d8b41c584d82b17a84d838b01838b00ae418c1c440406f30462c134015174633518b188c58005028228000a04105263814402814539e040000ac92dc4c63028640a190288cb6c215d018200144c38fc2625f8174a05028163a059a820e2c1041e41008e4110180905904c6098c1141008c5cadb040a9b25b828104037300a10140bccc60306e60ae412092031c382037982f3088248266a0904c745ce6a92752ed21549106d6aa148542a8a15aad51bda7458da763baa29153548a3112dc745 := by decide +kernel
theorem a23 : Q 184 0x402090586110542092090590c630861425ae09a7ac01540f2100c06088913854b6cd38ee271200140b80005020805100a0514e78000202840564a3e263181432051196d814465b610ae80c118b005080a261d7e134a05d28140a292c0b1d028ba5749769242a9225aeab542a14a3e921544a1d5a6ae6a21d3cb14140a05005c3002840014405102e240a09028159dc8c00a1064014414d0180c0a0a007226d9a735d289a5d2a028140140c30028400144028177230028419180428020a680c0605050011051db2391134ba5597702814760369aa3b54763b28ba23b1d8ec779bf43b43b287941c763ba5a6076b30180c763b080780ec76033980c21da1dd24ef858ec763b1d81d8a876a91da0761dc2e91828589b00c768b01a38779374580d144068a2c068c466a4908920361e0200c77822f088b45a2d168b458458b1171168b041d9168b45a2c6111626db2288ef1451c8e445c91c030180f239117201e449c9b4700c0688a0348e1db38a2894514494494514494494494494498ea248aab449449 := by decide +kernel
theorem a24 : Q 192 0x92161e28a2a63ccaff1069c824d6241b9242bbc8241041448a06e490482016082412288ba418252c81ef8103220896a92d50aa4492150a921544a1d4944a8ea849263a9571d15d492456f49209202a42249249208212051d492090405410482490ed02824a801054211248ace90aa4892156b128755aa1546da50ebcb69a31a887af2c50549157d245571549124b55af2b58943ab4d0aa2875e518c96ea2875ceb8f3e58a0a00a06180142000a20140b8c602143230c0502842ea008280c102828002824ec05d8a744d28163ba5508140a0502818000502082953c0a20140a29cf18c0a1902842e000a00810ba88280c118b005080a0e3878f84d28174a05028ae8163a05174ae28bc8ac8ac951c564529f94dca5ec8bc8ac8a7364565b62949c534e64e7e656d8ac92dc56791df8edf964c6c98d96767b36593767b6f := by decide +kernel
theorem a25 : Q 200 0x9248241081248b692412080a92496a124054849028ea4a1082412480681412540082a108924922fba40bde9042979d249241042409249247309202a4054820904921da0504950020a8422d522ef975cb9e8b8e852df96dcb5e924855215de6a92151ce2469cc9deb16a2847cf2c5054924820840924924925a848202a082412482480b2092248d01a0504890020484204100925b91048a6a1508249157c24122d3e1b9082412d70500550ed03c88913850d39048a3a15459fda244c589005037202400144028170a3002842965c3230c0502842ea00828ec102828002824ec05c489a502c77128b60502a4924924901640a3a920da49208242049249048202a08482248763b06048900404882010080010510210490000564a8e040a163e0020020414a60e40810916c26944c48805123a0515d := by decide +kernel
theorem a26 : Q 208 0x502e000140820a61f000a0514e78001402b252718c6050c814320502b2030462c01420261ffe134a05c050058e81524ea5da42c9225aad52150aa6a96ab516f69d16369d8e96d148eaa2851463a8c745004a25c32130c34a39128970d285851869473ad12e553b4295dd689718c4b4985c20180c11a518e945d723a58ee99a374b2ed2e374ba54924855247506d2d52150adb53550a42a76275430b4d5cd4d54243963ab2ef1d15d1236c492183c60232607020517620900000a204209040c8805102873a60020422d84884100a024925da482480a908924924820840924920904054120904921da050489002048420643206199180ac97ff3205c04a19c48671219c292330c815939d230a33233205c011f78c3320c7866733b32ce67322ecf6645d400824120b0c22048412090590c220aa4161492d84b5c4848bb204414420180c1110270a9451d48a2ded918ea472389 := by decide +kernel
theorem a27 : Q 216 0x1256ad0fa42a9219fd1ab55aa4d342a9aa856ab516d4738db5ab4d62d4d5423f7960d9d1b35174ae92490aa48ea0da5aa42a154d54290a9d8943aa29153550a28c752ae3a2ba00140b80004140a20140a29cf0000500ac951c4dc81432050c81432051d8220028028826180ba5020a667028140a05922915b225dd30cee66f8810e4105333c82476246c92492d9263bc4b2016410590414c6f14364921cc410410529fc425900b2016427fd20c1220427020e44100028141146005005100a0514e78002402b25371318c0a19028640a05673ce20a61f018231600a20144c41fc05d28174a0502814525814536496cd0f997ccaf0c9f05323c14c7f0d96c3998bce72c160b052a797fca5f0d96d9a5716d873173cf2864f779e2e0a6cc8790bc82f28a35f94d149629a00140b85000140820a637005c000a0144c0000408414060831802840513103f09a502e940a0502c740a29a00140b8000500414c5e05101180100ac989f72050c81432051196d8140608800a00a26203e180ba5028140a059a57 := by decide +kernel
theorem a28 : Q 224 0x48ade9242a923a836b55aad50a85313a4855ac4a1d5a6ae6a3aa121fcb1d4ab8e8ae84020906c0480a008140d841048e6124000142af841049043908408248d1e010024b0c28082a00415084492496a925da48d1e9021a410a6874828ea49269249249208481249248e6120820a155d209202a42243b40a0920020a84224924924900402125524924820904125525aa49d4920d34844924821754828ea554203481412540084ec20cb492cdba5da49aa9969250a85430e75d42aab144ac30ab0a96a4a156150c55a8612d433b55e6886fc800502e146005085740030085000a26180142004151040a0a000a09d80b891312058ee25420502841009241000049248208533f841474250a4004280104004024b2c82480082a10800140b80005104100a20140b86005080a10144c63028640a232db085d4465b610ae80c118b0862c2028987efa5c8e940ba502cd40a2e95c0b1d028ba57 := by decide +kernel
theorem a29 : Q 232 0x92492357840908214d4e10492482002022480400014d42002012596412400415084492852150aa24855120dbaa142c912edde5a29151228c5054906d25a8a85535492856b8a8916d768a1466a2861451922875ceba28cd541496104924904051004924100850284800000820040125b6812400809104002092090590c004120b0c220aa1850b050055024848a208881385c4ed898ee271292492d5241b492043480a9051d4924d2492cefa412090902491a924b47e1041050ace904901521121da050490010542112492492084102492492482090412492d524ea4901520a3a9284248269c29015201a05049500213b46842249d492d52491a7d0410a6974124b36e9249241042409249041050ade12405484480681412400415084 := by decide +kernel
theorem a30 : Q 240 0x922da0da4f5ae9770e75d06d55124ad47350a85553b51225b2da25b45b8ea5da7516d18da863a9769d50a28a2914524924924104204924b5496a92408690429b1d20a3a92852491cc24054054142cba412405484487681412400415084000a05c30020810144028170000a04080a26240a09028240a212e842ba03042204080a26c8e472205c88140a058e8145752492492410424092496a92d524810d2085333a41475250a4923984820a20a163d209202a42243b40a0920020a842492452435fc92090412091492439882088414b0f148b5916a25880b20164126b12844b2016402c803a41824408ae041c882491d992f960b05760aec0dcb61ce582c160a57f86a3ab999f1767f1d17771d451460bab8bb4489e88aea25b15d15d49225a25a15491d41b492150aa6aa148542a7506c964a254d5424931d45b8e8aec90d7f2492990d6f0410582452492494c82091492439890410414aef1096402c80590074830488111c0839104 := by decide +kernel
theorem a31 : Q 248 0x92b5259df491c7d2071748286ef4924d249241042409249247309041050b7e904901521121da05049001054210002817000410510414d7e05100a0514e780005080a101592db898c6050c814466d085a188cb6c215d2878209ae10267840513117f4b887a502e940b068e0514d02c740a2e95d256ad0fa42a90c8f0d4e8d56a399a5ce690a8550bce6072d7a355abb9e2da8e72d5e07283a387a86a24f9c1e5836f46c37f8a6a4925da48dee9021a410a6ef492492082120492491cc24104142b7a410482490ed0282480082a108924bb4855247506d2d52150aa6aa14854ec4836bb69ab9a9aa84872c7516e3a2ba928506d6a85522490a8551d50a42a8906c364a25475424931d4ab8e8aea49d4924924904109024925aa4b5491a3d204348214dce90535494292b524734924086901520a169d246a4901521121da0504950020a8422d527506d21548ec7506d5a8e68dbe8868536ba86cf46a5da5d8a5b4ec753b9bf5735176b36e43963a8b71d15d := by decide +kernel
theorem a32 : Q 256 0x10000ebe001c80088000516300040390000308f7bad0184f1b8dc74fc2b000c310c4c30c482403abe18e9e16186943386411c05470c8920344220344060300324139144e8f9147228e271283683696a97685524d52d56ab550b37b5ac6dad66aea42a154d534d18d450b2ccd54d45495a92cef8393a410a71f48286f74924d249241042409249247309041050bbe904901521121da05049001054211249249249240a94c892a9248e692492493a0a05450bae95495a92db3a4b5496a0f294890eca2e9024df4a286a55129c779bf481267a514d52aa1e9fd312562059684695ab43e90aa435bc357a355a8e669f39a46df150aa17dcc1e5cf46ab56d9c5b51ce5aa8673f473750d472f233cb06ee8d834f14d02d01503b3938410c7170310c0598002080000398410c5c7070185030a82c07686002a000805400010c33860b0a161890c8b41cf0c16142c317bc1b89197fc2936821e1492d844377120863b1d8ef37e3b48b18904ed8878868dc43c8e21c7710d4388789 := by decide +kernel
theorem a33 : Q 264 0xc000a84001c820aa00e42000002a10040d33cb6d8322511cbecb6d4c2729a682e5f180061909861891c80cb386942c30d2f38641612e1a531d2f3080748234a09d2cd712a1d2cb91d8e971292492414ccece906520a24d249048211049241041051040001086c35cf65b284cd05c15a49040140109209048208540ebe820902a200401082386c39c09cba3341705606000542000041007210800002a0a008188796db0e616c1239e44a2397d96dc42729b882e51581800150800010401c84000005420080710f2db604894472fb2db884e537105cbe3030000000041580e42000201006db610001096272c8e5b7109ca6e20b94560000018ebe06db01a278dd9570184f1b8dc757c2b := by decide +kernel
theorem a34 : Q 272 0x88c48670c19c82a000f6c41fbf0c7e719054064938619045145124224a24e24138904e44ba09261d8927124e249000c310c62433818f0a2007dfc3223221378fae30a26011470c2925b0880c068e2406480d100344068ec8a39147139125078525d08a30e45104104860920820100806a6102814d83883a5f04020107cf0420500c90510482884513e3804228804220a0180c068820344068808a2222114400430ce0000018c2081efc320820000f6e020b1211048442249a010084491015b6476472202288888451000c30c0c7850b121907af18618f4e340b1e7c1e5f047123120228ba030180d10034406b1203276451c8a38908e451c48448678f25924f0e492492ca0c95db277f3bbe2c929bc4ede9bc756494514494514612495592ab26124955aac925aac9559308e46000542000e410790391c84000010a8401034cf2db61cf3288e5f65b6a66ca69a0b9456060005420004082801c84000005420081a6796db0647239893048e44a2397d96da984e534d05ca2b := by decide +kernel
theorem a35 : Q 280 0x667320828ef070c30c830b201939908e72557b108df2557990887ae4cc20e388463e008417a23d04f82050041f7c100840a0180c067770406d301aa073c89c83506000c346b8c48467e1820f20a808c7ccb386c46415018d88470c320a80c0603c400f101ab8918ec713b78272c750a930ed8e3a5c763886422fc0c0000041841028b7071d886426f145786426f12582080136484d809b0800080105b64dec9bca81cf22721369b000c30d9a708a7c4844fe2897c2880223f0c026f1c2a3927130c3620f6fb108e1440180c0788c7620901e203c763b1c713b1c721f85c7638e1712588cc288743fa1dd0de86721a17d0af8a13d0684741a0ff2df6341ba0bd04f8a6f14de27ff4dc27e74d9f5cf9f8a07cf4e9bc71c4edf8e396fc71c721f90fc49790fc5069b8432190300000050820510ce2432090c864940b83800026f1102000200416d99d99ca80cb223219640030c3041e40785890807030c88d8a27ff0137892f0c30d02c79f1730180c078801e2035b10193b4b2e165c484dec71d8e2830ca49247f782c8ea35248585362e49e242a154d5438ac7553550e328aea6e1149721 := by decide +kernel
theorem a36 : Q 288 0x3220322e0ce151198640c30c48dbbe42f8c7f7130c4318908e1b9111471289289211251276249c29389c49283c292e865937124821845f82882712090481490d8249740c000c8a00a19081c00010ae040800080105b1389d89c48049221209240030c0324e888cc4030c3669c6246ddf0a1618618908e14245144918904a24a2b6249c4e2492de149c493a12e88c9a125e19c4867324aac12090486494938091fc012000c922040e00008a70288100010c8318816d99cce6732190cb22321964048b81911911910c864947f81861907e3203c2c48487e1861850b122e68a289211251589449d89270a4e24138927121965069241d25aa1466cc19c0da491285cb7a8ea852150aa3aa12512bb51d50924c75949c7606c361361905104e241219277619250606000000a19251fe0e000163010400040082db33b33950196446432c820820824828f700804028308140e3880402106e0840a008074be0108f5fa828620a21105363105108f3fa8291d980c06033bf82036980d5039e44e41a83 := by decide +kernel
theorem a37 : Q 296 0x1909ef03000001061040a79c131ec4320909b09bc515e1909bc750410012026f14ef809b0918400080105b64dec9bca81cf22721369b000c30c13afb34e16241a061911b14539e3445b613786186816345cc060301e2007880d6c4064e965c484dec7134321369b8410412182c8208040201a9840a0538e098c14df82010084db821028064828824144120a21145d00a21104120844144c2030180d10406880d10114444422884d88f01880003184102080004438082c4826304864121904831b283089742661000200416d887b10f2a073c89c82190c14d7867269d33e9970482422fc263f34e9870c84bfa5dd2de1329309b11e0000020d23e830922e907081051de026c0087f010400040082db1e3f6d8be540e7913906a0f6049246186642c8104127259c94af8c3043be0b2180230590272209c8827228e49c225dc91d9a28a24828928920124884824909570ce2412192529e0904864425d0890d8009248240000a1040e000086f01040164020040adb33b33950196446432c8c4004e249c88c192507923a854061a35c624251c949fe190ce320aa2312112557861905514512493c38449449c48249d03e24124aaf225d0492937d8927124e249 := by decide +kernel
theorem a38 : Q 304 0xc352b8c06cd38189013de3293c06400146e005178ca270000000081b6d8003900d0a4718664955802064951f80a37c012000c81432050700006420c275c0a0004320d4c18c18f6cce6733990cb21b000c30c19d11198640c30d9a71891b77d9a70b0c30c48470a1228a248c4a24a24a2b6249c293892432c9a08613df890ce241209048240aca0c324ba028bf004804804814321326838000281c04100010020b6ccecce5406591190cb20289c0c88c88c88674446619030c327fc6242c48370c30c2858917345144908928ac4a24e249c4827121964d0cb2680080402000080400426fc6341c30c062410a1f18d0422030180c0603000e40340186191031206240c4e063188783200193ee0100e0080406030180c06001c80680061860a17c541fb34e140f93fe2c6027df0c3621372a77f628a73c26f0c30d884dbe3426c0603d8801e203c407880f1da597638e43f63b1c515fb1c4d09b := by decide +kernel
theorem a39 : Q 312 0x1160654f8c06b18199000042a1c0458002a0000058dc23d917d63dbb878178dc78f043183389180ace4191dec19c329dc6430ed91d8ef0ef0ed5d992552fb324ecff6549d95d9924d66fb98fb493490592eb24f0e0aa3c00052767e00140a05c0aa1c002b200028a40001008db0c000c9ad9899be98ed6426c82d941e03ba5600a45aa8b570446472a151daa3b04774828d62301fa03b406a7f01f0c060b019a033bf808bc16c48d89db12165b00411da97d6db6db6c98623019a03cab80ce603e180c16033406777030ca770000a6f21a99c20082a5f000000008048601db60086430252196cd623c7d1c7db884f105e26e276f49208204840908409240054080408001001441000008d68d6bd56a09b20b82b030c30c087901d8ef37f8618221e03b1de45e1d90f65b6db42196cd623c7d79db8f0f105e253c4d := by decide +kernel
theorem a40 : Q 320 0x29055be80208281c0020804760830140463d0683980c260160a60f9e00216002081040000218012081480000118f42b5c5b8260163260f7e002159e0000a180008000010118f42b1c50f04c02c673c1edc0030c306740b1219030c32b1c68162426f0c32248c2841125145124224a2b1289389271389c4938924d001080082041000000482480000118f42afc5b8260160a6138f4a5814810020922d16a8208e238f45a156e03e238058c984df81482aaf40107904140e00100800100a2c10602808c7a154e073e030980582984db8006186063d02c48645a30c32a9c6816241b8238918919125d0822880c06034400d101ac480c9c8a389c8e27139145d := by decide +kernel
theorem a41 : Q 328 0x60000010c0041e700000080403b0db00a812589cbecb6e2139417894e54ef800000ec00009002010002c7c20800001183468c5bb29e0160a60fde000b270000b1f0001861860005708f7bad019b8dc0bc53c7e7000000004000cb0f136d8000689e37655c0613c6e57bee13e3ef80010b17002c3c0008700200458c076000160e001308f7bad0184f1b95df8a78fae060000280003800aff000001000210389db627004922337d46d24264e73c934941800618863031e142c4824057be191195de30a165738670c11470d0228bb9124060344068801a20340324139147228e25155e27128bb8915da52c0a412458ed50411c471e8b41cc07a5f00b1a5f1a5f := by decide +kernel
theorem a42 : Q 336 0x20d20aedd600821820104100804204023b04180a023068341cc061300b053082f0410410080402baf5d3ae7c20476085cb8201e402161e0804023b1d852f834e6fc7602a0435c4cd3480e7334266e6d6afa34fba09c0a415c7a0082b8704140800100800800a2c10602808c7a16fe07fe03098058ce7840f8006186c42ddf15b7e1465b3e5fd6be08602d5f0c3098ec51023e186c4673f0c684d80c07b11880f101ec463b1d8e3977d8cab4fd8ec70b892f622ebb1040cb470000430084020800003408c645c5b8260160a613de082b3f00832822e68020854800020100a62260d0fb06d01300b083c294b020148148140000209048b1daa0820463d16859b80c260160a613ce06000002cbc20810400010c02184000402102b6c43d887951cf26b11e3e8fdedc427882f129e28af := by decide +kernel
theorem a43 : Q 344 0x1180c1000861b8040000002068898f45b8260d05308570301991e0002c600c00000218100200a4000000206b06b1e8b704c02c2ddc213c164382010c7f63bb1bc100a0c670565e0b17c160f862b82c4f0c4704c6187e0b0dc2b182bcfa695d78040201008348a4000d653359acdf484f69a133416a1741818661780058c020ae9c000044300020860ae3c03b021e21e21e0430432182188432d9ac478fa41fb7109e20bc56df8a11d84ec1f60bb03d80ebff31afdd7df635f3af7d78ebb75cf90ee643b990ee6b27b9ac5d5be4355790c8643219aca66fa417b4d099a0b507a0c04000005124000024004105904824001124e08e7b2d8133416294e2f5c0c300002165e00042f3c040a00000206b1131e8b704c02c14c281f0a415e3a04140820820000041023b04180a0231e8b42efc061300b0530837 := by decide +kernel
theorem a44 : Q 352 0x10433bc4001020980204a4103ba4000611e371ce909ecde027ed1e4478006186cd38673e144c4e5fe36086068f0c3621378e144c49789470c362339f85131a110180c0788c407880f1d8827638e26555ec7638e245d7632e43c000862f8050c0800004321c208000040463d06b16e098058298443820666f8000b180010c1f0010100000103408c645c5b8260160a610fe00cc5740e199ae300000199e06db4c81ac7a2d0cc70184c02c14c21dc0c0065f8000800008627804000000206b0231e8d0fe09805829843780060188e0000065b8001043c14ef86ccaf1b329c0580015c6bdeeb58794fc6e05e29e433e00061f80001c8000230c000193e02004c23deeb58613c0bcc97c53c85f := by decide +kernel
theorem a45 : Q 360 0x1886010c00334bc021a4e010060000531131e8b704c1a016106010402000800810500a5f00800460d073013c68cd8298463820668f8008601080410000068118c8b8b704c02c14c22fc105a2e01045cd00410a90002014c44c1a1f60da0260161078529604020a40a40a000010482458ed50410231e8b4343c061300b05308b7030188600000219ee01406000000081ac44c7a2dc1300b0ce708a703019a0e0002c6081406504060000058c10cf702208100840108000006b06b1e8b704c02c019c227c0c333fc002c619ee2c61020b3bc00010c5cc4080008218567880adb10f10f10f10c10c866b11e3e90bedc427882f102fe2897 := by decide +kernel
theorem a46 : Q 368 0x8401000430f5c0410c6e1860344100e9401000000402000c30c1acfa05890680cb3861977e340b10ff3ff86073c340956fae372be030180d4fe006f301ad88274b2e4763b1c4e2612f1b3518904020b57c10d5705006905a7e9028020a412458ed50411a30230683980c260160a611de00a052d4f19a8e00a6969fe00002800004629e89e341d43e39e09e05e418008586048032c002172e82db6d9011834655c1cc061300b05308e70010b0c09c06580042e1d05b6d32023068cab83980c260160a611be0000069780150000004034df658053b8c00358f45a0dc6805829846b8180cd3700016300328200021a4e10408010400001ac08c7a2dc1300b05308cf := by decide +kernel
theorem a47 : Q 376 0x1241b4904ab67d065051b2e9248208209248241041441000008d423591756a099a0b82b0860b04090020765400950d8006001540206da613058046b5eab5653d1a482c9158106240100900000400020806c26d00080a2317d16d2426482c56c78a2b010400022400020010020006da048008411cf65b026482c5c9cd738008c000008821800435fc208009200000d60463d16e09805829847bd20528b6c3aa4034b5fc1405348d8100825306260fa0da0b59d161304160a0c0042000408380000280000118f435dc5b8260160a6143e924904104124924104124920aa4094844820544005400846bd4d6f56a099a0b993 := by decide +kernel
theorem a48 : Q 384 0x105c4e2900870f800820504104504385d0208040201401a41068298358c8b83680980584182c1f67bb83c1a410e076ffb7dc10086f7820dcdbce0804377c100d34b4fc037300804020d22900034d3594cdc8b911ed3426682d46e830dd718664000ecd2f00373d96e38006001640201db6199189299be90ed2729e49a482c94180061860ce81925dc4a206186cd38c485b10ce1861850b221145144908928a44904e249c492dbfc4926e24935249215990371d19a4912855eba9aa0da42a15475424a2576a06d424924b6df762bae82c87000149d9f801605b4e00640010a40001008db0c000c94d9899be98ed6426c82d9418048cdaf0058c06500086d38200410000068118c8b8b704c02c14c28bd24924906c20904124104104902521120920a20800004235ea35ab504c860b82b := by decide +kernel
theorem a49 : Q 392 0xc88c191706740c92d8fc4a20618664b8c4859c7e19c310c61a059108a28a24844945224827124e249c4926e271249b8915d000c30c19274109d73e251030c3669c6142d88670c30c2858908a28a24844945624138927124b6ff138924dc48a6e254200008600216008082d8000021820501208021000000463d06b16e09805803f8497804319c6e0021000100108021000000d023191716e09805803b848f80402087178201041b9e04167b8401000008041ac44c7a0d60da0260161060822b79c105c4ec27707804375c100840d34b53c020100ca290430402802b3f008348a4000d62337d3594c8af69a133416a474182e2f028240a1902e05bbe00640010a40001008db0c00a0326b66266fa63b5975b20b65066370b922b22b22b21b15b0ed4721dcd9b993732492492492492d9249ae266fa44fb556eb5582d5683 := by decide +kernel
theorem a50 : Q 400 0x249c30c19d02c4a2061866638d02d8cee3619c30c340b124a28a248449456241389271389c492abc4e2612f131d0000420020700000024124000008c7a0d62dc1300b0530957001009000028081c000197e020010080015b62762700492012486c9119bea36921325cce494c94a7804800021b9e1040e19a6e0002c60065040e0000032dc0090410000023068345bb29e0160a6128e0863000000565b8e104c86c1d9cbe000e570190b00080102b6ccecce5432c922337d21da4e53c90592532527e0618918602e829d861995e30451c30c8edb25892552fb1389899bea36926921324a64e81c0c320b0c48c15d9058618648ac01470c4e271389d32db124ed944d7aad4e4f413241648ac0c012001400803800e4700000000100e276db004922337d46d2426494c9059283 := by decide +kernel
theorem a51 : Q 408 0xc000337fd0ca8206033390000295db654fedb62fb2bb6d63db33b2bb30c46c3f7a7f6b0cd619ac305b0ca6c34cf873f8c0000070fb8ddbee104daf6cf820b57c072f8019be02080201002056d9d3fb6c5f2a39e4d62337d233da69a682c10e5352ba65c1033a5c00058d04002183e10408010400000081a0461f62dc1300b053098f03000001c4f6370784158db2e082d570000430104000400815b6b1ed63ca81cf22c6210cb66b11e69fd22fdb9a7099a0bcd394f34e987040ce8f00016300021bde1040801040000d0230fb16e0980582987438ce7f0100810e7708208000034645c08c5b8260163260460000840ec00008600482d8000066b801208200000460d068b704c02c14c259c0d80000142081d8001cde020800080102b6c4ec4e24124922337d46d2426482c9299295f := by decide +kernel
theorem a52 : Q 416 0x92490b248ea2da5aa508a855ac775485514d5438ac7553550e32c55cb0cd45741033b3c000328201d8e0008020208000000d0230fb16e09805875f81590dd7e4b24924924b24baca4da6d3c5925378b3892d98494514494517518492612556492ab2612495592eea4aac97520924eb708121042babc20a3a12498490000020412480400010400400416590a92a80082cc4400b8173b80190004016438001200548000210236c3000322364a66fa63b5909b20b650610492002a0001248208121024210240008201441000008468d6bd56a09b20b9931852960080490520520500000824122c76a8208118f45a1d4e030980582984d7820001d2e00747a08004381c20810020800003408c3ec5b8d00b05309a7 := by decide +kernel
theorem a53 : Q 424 0x4924bb4493199aa4922518d4d5248a25d4a1d495ac50924cd492757aa492ed215491d41b4b548542a9aa856a914e8adb4a175148a8ea851463a8aae3a2ba0819dee00777a08001dce000802020500004000681187d8b704c1a0d02b030c0121000020a000e40002a0a008039c4edb08086202410c4a2397d96dc42729b89b28ac2082416102092490582820482c224325526966528a24d2db2b2ad908d7aad4edf4133417056104120b0810492482c1410241651219d9e96d95956c846bd56a75ba34d05c15808241610209249058410241611219d8e96d95956c846bd56a757a099a0b8535aa49d49d146724763baa490a85509683690aa28ea84944aecb6a3aa124915daea115d15d := by decide +kernel
theorem a54 : Q 432 0x106800014920000000800936d020000a24c5118be8b6f21334162e6bc535248248299bcfd20ca41449a4924124172909520a24920820828820000a6f10d70d73d96ca1334170569253379ba797a8f27493c7f95145ca8a22190e5443533f26b1192fd263da4b099a0b258ae49299041208a3c7e982082016081488ba41814be00144629a29cf9099b9b145629a06180542000041007210800002a0a008188789c43db021c2d82410c860d623c7d25fdb884f13713711583b01b6006047200a36db6180dc889834655c70c066878380678341c0104020f20804870100a20928bd819510411dea73c5f520180463d168e180cd0eff0f0f068208208373051608b982203012092082f0704101821dfe0814143160b20820064a20144405108a20301a20a44128aac12406880c06880d101a28825125824128ba1115d := by decide +kernel
theorem a55 : Q 440 0x30cc8c48cc8c153b0c34a34191051c09c8ec4ec493b12486f13b62498998fd46d24d24164839c9352492ed12cc6437ab8bb6da49128c79af535495cd12a28494bb8ea8492497afa25d50a4924922d8412410492410410490e521121120a2080002a3c411cf61ae5b284cd05c15a48b692093d5d04144924104820924904820828820000a8710d8238fb96ca1334170560820820f20804720880c04832820e3882080462c1028285cd3608201c5805080a18b4d80c1c582b91882480d4fe080de60bcc220e23184b048c66a118e883098c633225c2534ac25c305a9941a752aea767a7ecacbb4b96db667935f3ef36f269a0be5e8e6375cb2d4e5a9bd1e531ca63c97ca635deef45f2bcde7a57c65c5378cb092f12596de72bc3de78bcf172c38e24bc4678c3894f1c5578e3ae30882080c604100524804000120800936d06e63cfc29dc0029ac5f45b7934d058a2b14d := by decide +kernel
theorem a56 : Q 448 0x90b45a2deee8b4589916260411da2c763b1de6fc003b1180cd019cc07c301e6c06680c5603d181800150800010701c84001805414010310f2db10f024723985b048e44a2397d96dc729f2bdbf105ca2bd8079879879862e8c329e619397f8710c0603d180f00f00c5d00799c4064a203c030180c501c01e01b4f2203c7101e20301e2032407880c06480f101e3894c07280c9155603c65c8780f1c76472391c88ba23912732030180f239117201e449c9b44060301a2280d12e80c94700d125144a24a28928928a28928928928928931d449255689248830cc8c34a264147abd34cc25c34a340a6a41a70572a56d98fd95274b952437953fb6c5f3bdcc62331fa4dfb4c669a0b3183fcc66818694619912e412a695861a51a04b0069c09ca95b4bb132e676b1e773e9742436631198fd26bda63e19a0b31bd9cc6681869461a512e414a5ba6965e186946814a1bc01a70572a54a1bda5d959758f66710cc62331fa4cfb4c7c334166307b98cd030cc92e8c2923323045ec30cf4f18228a28e04e471389d89c492a97d89c4c4cdf51b4934934907792eb := by decide +kernel
theorem a57 : Q 456 0x4319f4e10c0009160208200018dc23d91701dbb878178dc2b011630c06650580d8041001041000635e11ef4776ee1e05e370ac063b018ec763b1d8ec7628ed528ba491de5fc0603c710180c0603018a0340301d2d37980c060301b4c06280d34f5a4074b4de6035c80c074e203240603a5101e34bcc072d24cd40788ba57a7101923128b10b05f3f0b50b85be5c22e245a2c22e245a45c4ad23b0477a30188c06680ce603e180c160334062b030c30d0608bd86182c3228a391586c493b12486f6db138911b4fd46d2786482c93491580342c0184db6d82006cb31d88c77e8eed1df0c760b1d9a3bcd7b0ca606033e3c6033282196600c30c068821822c208000635e35ef49ff6ee1e05e370ac0c33e1c61ac6167bf845a2deef861a058608b45e88b586965db10f621ee4d623c7d27bdb8f0f105e26e22b := by decide +kernel
theorem a58 : Q 464 0x6000140820afbf028800b80010a0564b626000145005084140608318028405071cac7c26940bb1028a05174ae92490b248ea0da490a852da48542a50ba4a27551d50924c749558aeba001864261461890c8186242c28c31213786142c16249011251242451489231289389c4ec4e263b89242cc61861a0583e9e170b7cfe0b3c34085c342e170bd216b0d95972cf2ab349edb6d8bee7a623e9fa517b7a66f4c17d33425e2b030d8621c2c0c30130c36db6db6dac7873b33872c311b0fd287dac3e1b0c16c3358612761bedc0c30c340b07bfc2e16f97c30d02c3085c2f485ac32b2edb6b1ee7a623e9fa507b7a7c3e982fa66bebca7b2391c8e445d11cc9289288ec763bc8e445c9879afd4e399470ec7688a3b48e449c8a289449451251251451251251251251245d57a24a851249000043c10c10db0c06882c020001847bdc6b01dbb878178dc2b := by decide +kernel
theorem a59 : Q 472 0x24924102420890d8420492002a0280408001001449000008d68d6bd56a09b2e382b000003fdc00040008003b6c300005402180101ce11ef75a0309e373f7f0af3fbc86fe72592492776492c92eb26b4da6d3649bdb4dfbecbcdfaecc24a28a30a28a2ea30924c24dec925564c2493092eea4aac9740030c86144c31219030c48c28586244ef0c16142c4920224a28a449452248c4a24ec4e263b89c4e27124aaf124a41249f9e102420857e384147424930920000040824900800020820828125964824a80105988840a40b1210144123a14498100020a00814800000810820904536c4c0b1200809122492d50b24492150aa3aa148542a50ba4a27551d50924c749558aeba00186005100028806010a00144c3002840524082a208141409005049d80b89155626240b1dc49308145 := by decide +kernel
theorem a60 : Q 480 0x4924820820924924820820aa41ffe905144800a80108d7a9f8ea86826682e673d6a927521648ec74669242a154d506d2150aa3aa12512bb51d509248b017508ae8aea4924904ac03d20ca41449a4920905504824920820828a2000011ad08d7aad413341705692490b248eacdba5aa42a156b1d2da42a154d542d3463d54d542ad7965ee5866a2ba924924120824924920820810d20ff74828a2400e4056788239ec7dfca1ca133417056008240000200852584209359200000a082ec440fef104175104120916da58244339e041c84800430ce00054001041a619041002200102c484412114610892ab00805102a2202b64723b2391011090444040d007003200650403ffc00020802004a20000003408c3ec5b8260d0fe702b := by decide +kernel
theorem a61 : Q 488 0x249242a1647777a2f45b4b548542a9ab6d21649356de2b153550e328aab508a4b25a4124a07e10218410b0370828e848b61248000081481784920100005204e10020890532c82480102a124a05ea14b542a83389242a154754290aa28ea0d928951d50924c752ae3b03600186005080028806010a00144c30028804140a480c10282800289b0172205c881457722a1028a9409d248542c8ea0dad52d50a85c93a48592475438ac5475438ca2baa115d50c92130582c15d81b92582c160aec84988bb0582bb21249260ae930925b2457492da4924820820924924820824920aa4194828934828a24005400846bd501f56a099a0b82b492490410412492490482082a90803a4128a24005400846bd4fcf543469a0b82b := by decide +kernel
theorem a62 : Q 496 0x2492490ed205449249248151443b99a5142da40a05489163ba502adf0608e7b0d8737984cd05c15c9249208209021618a492490410450416979c820a4b9041758a4220828824403a4179c122053020e424104800008104a08e920100004124984244b2c8248008730473d96c34d058a53903f01200002041249000001049260082259641240043908441b8239ecb604cd058a53903749249245b082410492082082482a9089049051040000211af51ad5a826682e0ad245b49209411d04144924104104924120820a208000046a11a7dab504cd05c15a4904905520ca42249241241548448249241041051040000235a35af55a826682e0ad249552a8922daaa2895512443565443e4d623d7dd6dd426682c962b := by decide +kernel
theorem a63 : Q 504 0x124924820840924924920917520a6a928524104140920803108140180c1512400484100804180020420420920ccb01901486000580082c15c40a41de9a40102122db0b2e442028140a054a0de92506742c8ea356ab55aa16142c17d242cd649aa87569ac5a9aa855cf28aea845258aec92130914582c9098cc160af05904f451460b0584924baea2ec6c92452524924902a2492492490294512aaa52240a0548a16ad2810508d7a8d473469a0b82b492492054492492492054512aaa52240a0548a16ad2810508d7a8d47341334170a6924aa89249551444a89224925124ba23d7d76dd426682dd15a4924902a249249240a0544aaa9489028152245ab4a0414235ea351cd04da60b853 := by decide +kernel
theorem a64 : Q 512 0xd88096185c466190219f86218c8858683389860a90f0a1121bb8621923bcdf8ef0a3b4516292413887b0ab0b91c2a2e86506f13854a1cea14b5428cd419c492250aa3aa14855147506c944a8ea849263a9271d15d49249208210249241041053548200ab040a1a1240505569ecc49029aa4a10180c151240048411249249241042049249045202a41486fa4824101504904901418849028030182a248009082249435d2867a1644934d6a2a90c785fc2dd42bd34d0b08f5354d369bc1d44af73abbcf5d451400120905861105404a15e92c308a6a1541209429f01541140180c1110570a1a7850a29a85543b64b4ba5492492082102492496a92410b09f4829aa48208508248200c420500603054490012104000c300281041612e05100145847e180500acc17c4c0014500410584381590180c3bfc0142188995df80ba0ff85598140a0514960515d := by decide +kernel
theorem a65 : Q 520 0x618014402802b308800a2e8f0c00a20b9ff020a05670105000ac9a200c06050710f0f00d1314f6474a05d28145774b2e43c0a281800090b988f800020a000010042a0a008039cb6d33c20e4404857f894472fb2daf309cb117341728ae490982c160aec0dc92c160b0576424c160aec15d9092493ab82ba4c24e73c915d25562bae8000b86005080028808c05000acc43f72300284190051006030282801c89b669acf5134a0502a4924920821024924941dc24822901520a6a9241208a02a0925084018840a00c060a892002420800a06180142000a20140bb9195005561083230105000a20a680c0605050039051db22209a511420502a492090420492482082092492510709208a42481475241b0803108140180c151240048411249250ff48221c3dd2085877a414d5241b4924104240a439d249286b8482082906f48200c42050763b054490012104 := by decide +kernel
theorem a66 : Q 528 0x248000001801001281048051b0da0000b1314d172afc84da668b0771456920da4904ac51d04ca0a44fd249041041249048208288200001655d08d1aad4139982e0ae492990482442492489b8820914897880105411168b129218302c5c083914462fa2da684cde4f8b0971456061800050041626e08c0045a2c02390051961f861866626c9a684cd71b308f6456ce8c0800004002912f9200000801000a6d887048086020288c5918b6e213c768e28ac5cffc920820824904104820040304451089209300080b1317d16d442689a2c21c515880010000110114828b1808000308f7bad0184f1b8dd07fc2b0300012100002080390800002150500401ce5b678be107220242c1c4a2397d96d34272c49cd05ca2b := by decide +kernel
theorem a67 : Q 536 0x920da4904ac5dd04ca0a45bd2492410412490482082892000011a8d69f6ad41335c705604189004024000010020824036136800405358be8b6921324d162ce28ac0030c00a10005100145c3002842ea00159c0214002b2680c0605050039136c8cbde944d28163ba5508140b24a632e2bf048241058abc92082090494c10445a2c520c0001746288c5379099ae3161ae28ac0c000001001041b0c00036c9f1bb2ae3b09e37453f433f0ac00650040000010000010081861850001cc4f937909f26b4dc7cc2bcc62b92410411092418022411104030445111106000122c4c5f45c77a21344d1614e28ae490410488492082412210020a82445a2c4a550410021c8a2317d16de426d334584f8a53 := by decide +kernel
theorem a68 : Q 544 0x438c792632492776492c92eb29369b4f164955a6f1671d5985145146125145d46124984924955930924aac977525564ba924928c38409082162fe105350924c2492000020412480400014d42490082496592480082cc21009202400200208001000041201b0cae800405118a6b17de426c9a2c41c515841249201500009249040908121041200040051240000211a35af55a826cb8e0ae49208209148bb8924922be241048a451c400b2c150485c2c4a55060010e45118be8b6f269a68b0ff1457248208228249041045040080541186c31483006606c0005118be8b6f213219a2c3dc515c9208209148b78924922ae208245227e2004150485c2c4a55060010e45118be8b6f21334d161de294c0036230555c286487167c322808a7e1886310c2c334c4c0221e18524b6111de6fc77851da458a7908e21ec2ad3138525d08a870b91 := by decide +kernel
theorem a69 : Q 552 0xec02bb218601500611ef75b49b8dc6e05e158005234a261a51918e11c812d3b4a24ba3c30556279a64c30c82203a4179805e609c2879e144c85d41321c53d89cd3c9249248241041249241b49048209248255269065211255205040000211af546bd5a826682e0ad249241208209249249048208467d211255205040000211af5461d6d9d1a682e0ad24920904104924924104108cba4224aa40a0900000846bd517f5dcf41334170a6b54906dd49d1466a4763baa490a85535dde8bd06d2e5451d75424a25475424922c69d422ba2ba92490aa48ea49a5aa508a85535d52e5453550e2b153550e32c55a866a2ba081a33e006400ca0808cb80004010020944000003408c3ec5b8260d118f02b := by decide +kernel
theorem a70 : Q 560 0x30000a04673de20144028170000500ac8144174780a19019020ba80c118b005080a2629e02e940ba5120144000c0002802b3a8805100170c28020a05440a26180005100a200c0631005048141c763294f6c45840a28145d74b2484c160b05761b2630955c160aec84988c160aec84924955c15564c24aac917524b615186015080039041570542a12a930000aa540200572a486f6d84ca85900846bd56a351a682e51581860150800390415700a84aa4c0015480206db09950b20108d7aad46a34d05ca534920920aa422422492090550482492082082882000011ad08d7aad4133417056061b90390801c8041e701c85cc6dc0007690040db61366fc4c82c9c4a2397d96d799b29a682e51581000008005236f24c00010820014db28240b1f000a2317d16de729e6f29c5158ba3 := by decide +kernel
theorem a71 : Q 568 0x28140a05c63028640a0564a605105740170000500ac8144c00004080a230c1063005080a2629e02e940ba51201606c45aa8e7a853ab54e8a338ec19c75248542a8ea49a42a8a3aa12512bb51d50924c7498dc7606c517466315915915d7591992d914c62b22b22b39ef1496c8b97fb990f762b25b161645cbf94cc6cea63dc7b26364b65b64a62e77f3bf9df5dc39dfddba338e7c30c308cc97aeb0c31bd17c23386364b19c71c66ec924920820902173bf14904104484144120810bac425900b201628bb0857629080e905e7048814c0839094924924820824085cefc54bce418c8059041637f2412c805900b14105100b040a201d20bce0910298107212000c30028805005661100170131020a05470c00a20005100608141c46206226c7624555e940ba595560515dd2cb90f028a20804800004010b9df0a49362208292c410555c9001310141050040020b6c9b8265426c0813612 := by decide +kernel
theorem a72 : Q 576 0x1209a54e45e209138820b21f10415d124000020810b1cf0a48040200908280200105b696091029810721292482082408586292492490b8820890828820814425900b201640857629b301d20d4e0910298107212104cf310483c4105258810b2070a06c092080010042ba149000004841448200145b696091029810721210013498c634a26463d47204b4c1a51258ffe182ab13cd234a24a4bc30c82ac3a41a9f2f471a5a4999b7c288fbe945c978990ae8e6643f14f62774f240018c604140a00ac8cc4005c3002882c7bc0828159c3002880014461820507106300504e29e02e340a294f4a0515dd2cb90f028a209209aa6208292c41058f3850b60400082880415d0a4800002420a00800416da582440a6041c848003000414464662002e000144140a20b9ef02b380005100a2014261820c6201440285b34fa502e940ba510510574485b104904d31258823be2082c75c09008001051057429200000908280200205b69609106738107224 := by decide +kernel
theorem a73 : Q 584 0x2492a7287927f82c9de0b25fdde8be492bcb0582c0dea292f24f2c160b05366cf1c7125c1497321f8adbe51646f2e43c52592c0a050281718c0a190281599378144646620b25f005c000a0144c00004080a230c1063005080a265b3e134a05d281606c4121a28b24f318ac8a2baeb2298c564564567762b6d9172ff7321eec567762c2c8b97f5af98d91998e47ec98d99338a292e4be68006000140144164ae056649e20230020159923e0190001440288030462c0144028996af80ba502e940a2eb249248208240856dc524934724820822420a25900b20164105d4480580582452101d20bce0910ce78107212000c34a261a51a531c8fc7204b86944c28c19974a8e1a5130c34a39a711006030711a518e94525e974a2aaf638e5df69762292f4b280060001401441646e05100170c28105028986000144028803018c40c4402838ec715a7ec4e2abd28145d74ba594d124020004010ba8524000014105924128805100a140d842ba142d80200105b6960910298107212 := by decide +kernel
theorem a74 : Q 592 0x61b903908720720107900721080000720a008188796db0e616c72086431288e5f65b7109ca6e20b945692492414ce54e9050b6924104220920820828820000843644e7b2d9426682e0ac0800000024000400020806c368090101795e2fa2da8fa1d1345e578a2b04104100824140100820aa010a828020100805500854148b45d20883908120211af55a826a53ed305ca2b030c86542c301d8ef0dc85861865476a91de1b10f6c4e21e9713887aa623c7d30bdb8f0f137105e22b030002a10000208039081200002a0a0080710f2db61cf3288e5f65b7109ca6e20b97c6001800051054181599378800b8000480564b7800001440288c3040a00a2014402e02e940ba502814590f81450d88209209a54e52e209478820b21f10415d10490412880510415062082c97c29b39200000908280200205b69609105bb8107224 := by decide +kernel
theorem a75 : Q 600 0x9252df96ba967a92c759bf52bf5172a44dd44f77cdfe63d33bd73fc9af466becc5e7334266e6c33e2b020044afe01a0c2c08b148ec00b9700018478dc730184f1b8dc2bda3020d00020420920014000104880d84c43d010c083914462fa2db884f134534515a49241048209249021a4142da49208281051040002e6208e1b1f72d4d84d360b82b49249243b48151249252b74920545120794a44a44814a4522458ee9cdfa0571e0c11cf64abe187de61334170572482082411495bd3041108058205117482a0902e1c00288c534539f213373628ac5d18006000140820b2af02880502e000500ac96c4c050c80c802b2db084140608c58028405132dff09a502e940a05028ba574924859247506d3a92150aa3aa14b516d42b6d285d4523aa8ea851463a89b1d15d := by decide +kernel
theorem a76 : Q 608 0x49299cc7d4c5d252c7e545172a289eff339558d7cfc9ac466fa647b4d099a0b987f8d24824822196d213074924104a5fe820a24820820a20800033dc435c89cf65b284cd05c15a492490ed205449240a8a20544a20794a44a449163ba502bc70608e7b2d92f77984cd05c158006000140820b2f7028800a2e000500ac989f0005004085740ac80c118b005080a265dfe134a05d281612c0a058e81457524924921da40a890ee66902434a449240f2948948902a45122c774a0576e0c11c361b0e6f3099a0b82b92482082294c1044201608242e90a09020000a4b9c5118a68a73e4266e6c5cd78ba3492487694bbd02a292e749249240f2948945121da05440a91448b1dd2815d7830d70d70d8737984cdcdc15c925320824a60822100b0412245d20e63e09105d381072288c534539e2c266e6c5158b257 := by decide +kernel
theorem a77 : Q 616 0x24905339efa427ae905279e924820904124920904105104000183e21b047322f2d9426682e0ac0496430882492094f1f0820c228b7214814816d9660be86b9ecb64efea613341705692414ce76e9053af9d3a4142da49248253874104924104104a288000303c435c11cf6687e5099a0b82b0860825a6ae34cc21d8ee5bfb90b7214ce73f861b90b723b5332dd23bc33e1f4cf4b96b1e9cbe972cc07d5335d4fd32fdb5336a669a0ba98ad4e3d253879afcd3d498fa97fa52d7e54dfe28b953778a29b7cd9e54cff5fff26b359be995ed34d34161c71581869afcd5e69e028262e010659e00020400020220280db58f10f60bf70268f635f38e4d62337d327da684cd05ccfe66e1bf15a492490533997a4142da4904120a0492410410510400017de21b2273d96ca133417056041a0002924000102102004102102db4b169621631c8b18e45118be8b698c26682c50db8b327 := by decide +kernel
theorem a78 : Q 624 0x834a9d01c0104124000102000104880d84c43d030fc09072288c5f45b4c61334162cffc515a48369249249099a4142da4904120a20924820820a20800030dc43644e7b2d94266ee1e0ad24104a7ee8249041089241041051040001085386b9ecb65099a0b9b37020d000209240001008100200205b682442c6041c8a2317d16d3184cd058a83175ce208209f781049201000909040048b6d2c1220c2f020e45358be8b698cd341628ac5943861cfbc0000100020076c300072058c0100e708f7bad6184f02f4f9f0af49fc0834004900002400800916da582442c6041c8a2317d16d3184cd058b9af164ee92082538f4104924104120921ca42242241441000061388239ec35cb65099a0b82b := by decide +kernel
theorem a79 : Q 632 0x1802400a081321b0010400040800040440501b66713b001904922337d21da484c9059344f245692412414ce88e90a1fa4924124394844828920820828820000c6710d70d73d96ca1334173c6040000105020a16e48000204204008104105b6962d2c42c6390c8e45118be8b698c26682c50bb8b437492554494f3d2973aaa28955124b3565563e436230dfa667b43613341742f29a48209509d04124904104124394844844828820000c5f10473d86b96ca133417056024b21844124904a78f841061141b90a40a40b6cb315f435cf65b35cf53099a0b82b4916d249213348507d20a24924904a82e82092482082094510000627886b8239ecc77ca13341705610c16e420481c84083ce407217339f000c0720ae4b601036d2e13503c4c8311c4a6b97d96da9e53e534d05ca2b := by decide +kernel
theorem a80 : Q 640 0x40000208105279f240000900200145b6960910b180872288c5f45b4c61334162e6bc590f8106800920000090020026c241040200249e78a2317d16d3184cd058b9af15069249248b6104820924820824124394844844828820000c8710473d86b96ca133417056024924122de10409248241bc20830892ca85204905b65b235af55aa91e826d305c15a490490a2fa414a23a4924124394844828924824104128820000c7f10d70d73d96ca69a0b82b0860b7212ca85332dea98c821d8ed6e42dc85330de186e42ca8ed4ccb748ef0cf8fd33d2e599d487d2e598efaa66ba9fa677b6a66d4cd34175315aa13a4a82fca79bca03a93f752ff4a5dfcaa3fc5172a8ef14546fa33ca9a0ec6fe4d66b37d337da69a682c39e2b0301a8be104050fc01800104044100010a0400018ce01ac1ac7a2dc1300b145702b := by decide +kernel
theorem a81 : Q 648 0xc04cc0542e4b607210041400e42000002a0a0081a6796db064723989304864f894472fb2db5309cb4cf341728ac00318c0043140a041059ff8159005c3008502b34c7130c000284051186083180630818c4cc97d89d2e156605028b4bf028a4b028ae8006000144144105d738159005c0008502b3927130000a101420288c30418c202840513669f4a05d28174a05140a292c441b0100000a24800040104004004165a54124004398239ecb604cd058a5394b7000c00020a056435e00b800204286c0ac96c4c00102000a20ec110202802882694602e944105a5b81453440000009838004000801db0c000150086004073847bdd680c27817a95f857a3be20820100a041040a529e4804002424100122db4b0488323c083914d62fa2da6334d058a2b1652f80004000a4f8004000801db0c000a8163002039c23deeb58613c0bd497c2bd28f := by decide +kernel
theorem a82 : Q 656 0x1200008020a4f1e49800020040028b6d2c1220cd7010e45118be8b698c26682c5158b2174924916c241041249241b490410482487290890890510400e40667886b9eca73cb65099a0b82b000145c00028104175ce056401700028056724e2600002040564060831802840513331f09a502e940a05028a4b028ae800000507c0004000801db618065f8080100080e708f7bad0184f1ba9bf857a41e208000041020a4e7e49a00040b01000a2db4b348832dc043914462fa2da63ca79a0b14562c7fe0800d86a078300d26476c24c168b6cf4fdb6657ec2263d1683406130681588fb841049048b7829044124920906f21840924b0054194cde7e966528a24d2db4ce55994fa1ae7b2d94d7a9e53cd05c1581000008021249800204008008b6d2c110e40405118be8b698c26682c5158b1ef := by decide +kernel
theorem a83 : Q 664 0x4924b058294e78c5761b263318292e422bb21960b0525c845d6438e3892e42292f187129cbe315dc721e2eba8092c20412482493c30830892ca85204905b65b235af55aaa0e826d305c29a490552197f4844924905504124104104a248000046b4235ead0fa09e6fc170a6020000144800040104004104965a54124004398239ecb604cd058a5394ff4920920a674f74865fd24904394220a24104105104000165e21ae44e7b2d9426682e78e492582c14a73c62d3be1b263318292e42292e432c160a4b908bac871c7125c84525e30e25397c6280bf13441000008204149efc9008004841000a2db4b0488337c043914462fa2da6334d058a2b1645e000009eb8000100020076c300072058c0080e708f7bad6184f1b8dc2bd227 := by decide +kernel
theorem a84 : Q 672 0x4924904394104924824810d204a4142da49041041441000068b882386b9ecb65099a0b82b49248208209249021a414a8ba49041408288200017312270d8fb96a6dd69b05c15a49242a923ab36e96a934d0aa6aa14855ac5356db4d62d4d542d0f963aa19a8ae8820100000810414926c441052585211057640041440840801040820b6c9b884ca84d8e4409b090820100000810414926c441050ebc800828810810020910416d9371099509b1c8813604000002920000410800102084d828b4b021c801050b6288c5f45b79099a0b16a3e294d248248221d45d2197f492410e504124820820a2080000a21ae44e7b2d9426682e78d248248299d43d204a4142da492087284414490410414410000597886b86b9ecb65099a0b82b := by decide +kernel
theorem a85 : Q 680 0x9249a4920820824924154828934924120a041441000008468d46ab51b3305c15a4920820824904124820904144100000b6fe8d46ab56dfe67caf9b7f4924820820924905520a24d24904140828820000108d1a8d56a09ccc170a61274201248000009249241042d41c20a6a128520021400a54bc20020029964124008151044924924154104924924154812908924104820a248000042346b5eab504da60b82b4924920820824920da4904826504924825520a24d20a20800004234fb46ab5653e660b82b0820100800ac002492490410a1b08281b480089002080080082cb2892002420810402000002814492482085a8f8414a9384a1480085080410010010596482480102a24 := by decide +kernel
theorem a86 : Q 688 0xc06998086218c0058608240008018d7a27bd06dc6e09edc3e158820000102024900598500104122036132ba0010e45118be8b6f4cde99a29a28ac08000040809240028000209101b0995d000872288c5f45b7a613e99a29a294c0005170c00a10005406010a00159844c3002840014944102828002827602e244c4814555e2516c0a05000c30028804140a88180428140144c30028400144441028281200a09d80b8902e240a292f128b605140800004084120014004104880d84cce819020645898be8b692eb24d14d145600186005080028800a2e010a00159c30140a10ba8005640608141400c44db232f7a5134a058ee95420502a492aa2492554512aa24966aca9a3fc86c47afbadba9a682c3ce2b := by decide +kernel
theorem a87 : Q 696 0x49254b6a5493c9d2a9baaa28955124b3565563e436230dfa687b436133417557cd780824164304124920b05044120b0890caa5994a28934b6caad908d7aad554f413341732600090482c20e658a00925864220aa0905861105476814224ae142c85cd78514d42a977b6952ba59420820820b3092012000c904100373cd51e6886110697886b9ecb61b29a682e0ad245b49208255474105124820886824904820828820000d2712270473d96ca1334170569249005210109248208148212a082aaab53f94a4011100b30e8d47346a34dcdc15a4924aa553f40a8a54dd2492552a8149255205440a91248b56940828d68468d4734133737056924bb4855247506d6a92150aa6aa15aa471dea27542ea29151d50a28c751b1d15d := by decide +kernel
theorem a88 : Q 704 0x249295ba190822186102480284520ca4516d966a7e82386cd1c39bcc266e6e0ac2092486104431216642902490284520c948a2db2cd47d2270d995787379bacd05c15a4a56e924921da557740a8a24924876902876902a20548a2458ee940b4fc19c1f8238fb8737984cd05c158cc820106ade0828115670083102040a089171505023460460d0730184c1a0d02b9249248208240a2a4990232016290882bb241208058848a42201608828807482f382440a6041c8480012482416104480492c308a6a154120b0822803408892b850b0a145350aa876d2a574ba5493492aa24aa8e954fd54938a2554492cd59534df90d88c37e9a3ed0d9a682c41e2b020d000105020a16e48000204204008104105b6962d2c42c6390c8e45118be8b698c26682c51038b55f := by decide +kernel
theorem a89 : Q 712 0x92492a9569d02a2959f4aa0544902a24902a44922d5a5020ad1a3508d1cd04cd05c15a49249248208409249025202a414acba48241015053548202a08280340a0920040a88204824924308104920d8592a16642902490552a9f805452b1e329125b65b211a3568d1cd653cd05c158482490c2041241b182ca0902482a802a29587194892db2d908d1ab2ae8e6826682e0ad24ea492482432b0409249044ba901520a3a92852412080a829aa4108a7a082487681512400484100492430c20c30502481544520ca4496d96ca268d5957557f41369b8e0ac241248610209241b182c224124154015149738ca4496d96c8468d5a34734133417366e9275249241082281449204a410aea41475250a48241042e6bd053548202a082487681482480102a24 := by decide +kernel
theorem a90 : Q 720 0x249548151249240a8924aa05440a91248b56940828d42347347347334170e69249a492481aeba514ae7a4924902a2492a902a205489285ab4a04146a11a351cd1a682e0ad24902aa40aaa2a92055492a9205440aa92a902cb4902f9f4a44a16ad2cb40828468d47346a34dcdc15aad3a49551255775557beadea25548afa4abcead77d357f93588cd34d3e7334d373622715805904106175d740822b8e015102010541208a16a82083408c1a0e63b098341a0569249a4924954ad73d206b8e9249240a8924aa40a8815224a16ad281051a8468d47341334170a7249041028a08a4ade982051090402c0a20a42e905440b2e06ab8540144629a29cf9099b9b1443e2e8d567d24aa892963aaaacea25548aba49f2ead6fd56df93588cd34d2e7334266e6eb5fa3 := by decide +kernel
theorem a91 : Q 728 0x800004084080920d00020a20506820020b95f1029ad300102122db34e422014402a49242c923ab32e91cd246f68551d50a48ded5ec551d50ded148a9aa8514612c574002000010210202480010082f9dc40a00208041440a9820102102d84d289a502c75249216491d493489690a8525a8ea852150a4b53550e2b125a9aa8719612e5cbba492aa24925545112a24892494492e88f5f5db75099a0b74569249a49249205449255548159a5224920554a44a44815224a16ad2810508d1a8d473469a0b82b00b2015160086702091901b040c40a10482285e070118341a0e63b098341a0569249a4924902a2492aaa40acd29124902aa52252240a91250b56940828468d46a39a099a0b853 := by decide +kernel
theorem a92 : Q 736 0x249208210290a4924924b50820828104820a04901641240a3a92cdb80d0282480082a108100124b7220914d42a0249048255ffc308a20904b5c141141da079112270a1a720914742aa1da24ac589000dc8090005100145c30028400159c30140a10ba80056476081414001413b01764dc4d28163ba5508140a924924924059029aa48b6924104840a3a9249041041408482050763b060490020544100020004144080920000a04084160020020420b4c1c8102102d84d289a5100a24740a2e95e48a28a98f3afbc41a7209358906e4920904105105762924104104144120820a8ba4182441ace041c882080412002002851d0248000041440a0020020a2054c0040840b6122122100a20156a94296a854ec8ea490a8551d4934855147506c944a8ea849263aa371d15d := by decide +kernel
theorem a93 : Q 744 0x1249249248589d202a4147524920904848124a1492082082856708241050768141240041508449249250a412090912410410490412082482480a9089248d1da050490010542112492482104092492492082410512496a9240548297b0824820a00d02824a80104dacbb84224924904208124924924104120a2492490b0fa41425841209050068148248008721088b6924924108204924820904124104904124a109209185202a492cf380d02824a801089249241082049248208241241048241241240548214969248b60340a4124004394924120840a6a924904104144925a84901521240a3a92cdb841208280340a0920020a84224924ac2e90b07a410b6074828ea492082120492490482082856f082410507681412400415084 := by decide +kernel
theorem a94 : Q 752 0x92492410412492490410492482a908908905144005400846bd564756a099a0b9934924920841140a248208241241048209209202a4054829aa48b63b40a412400815122492492b1f82a289248151440a89440f2948948922c774a05b0e0c89cf65b2beef3759a0b82b4916d2492090414492490533b1fa0924820820a28800035fc435c11cf65b284cd05c15e11611020c40a0084141104022d545820820463d168b0f80c260d163719349249208410249241041209208241209209202a410aea492d980d029049500213b11018000081000e0001020480080440501b6271389c0120904922337d46d242649a4d8bc9c9a49242c923a8369242a15d51d50a42a15d51d509289d5a8ea849263a4aac575d := by decide +kernel
theorem a95 : Q 760 0x2000001408285b9200008020801004105b69665101c883914462fa2da63099a0b14a62d97d249048209208209241541209051240000211af508d5a826682e0ac2008582048010208b900a85400302050550081b6970d97f19008d6bd56aca7a34d05ca2b49249240a8924924aa40a892aa2492aaa52249250b5694082846bd56aaffaca79a0b82b49249240a8924924836924aa40a8924906d55520624924aa0524a16ad2810508d7aacaead594f3417056924924154120924924104124905520ca4224102a20000108d7aac9ead41334170569249241200ab040924820820920824105354824810d202a414d5245b1da0544900121044906d249041441249241541249041041449000008d68d5eab504da6e382b := by decide +kernel
theorem a96 : Q 768 0x124924902a24924814a28814a24902aa52249250b5694082846bd56ab0ba34d05c15e0a2d945018814004141104042d50410231e8b4583c7613068340ad249248151249240a8a20544920554a44924a16ad2810508d7aad560741334170a6924924920d8410812490410414d52082410502480a9089053549420340a0920040a88202029102b6881881401082822080a55808118f45a2c4e084c1a2cee05610c305950b0412aaaca8ca84a86f0c32ab2aaa54374aa86cae976672a965b211af55a8d469a0ba98ac0046082006082082002880001ac08c7a2dc13068b37815800804801410264360020800081000100880a036cce27600404922337d21da484c9349b33922b := by decide +kernel
theorem a97 : Q 776 0x1245b4924820904904aa8e820a249209948329089051040001b9e208e1b0d96cb94f3417056ad0e92643699494cecfe995036995144cb2ca65b8ecba2337d76dd5e53cd05ba2b49208204840908409240054080208001001441000008d68d6bd56a09b20b82b4800113b3f00249001900041000208288200002885386b9ecb5909b20b883492482048414d9f84900005020800100144100001443644e7b2d25d64ee1e0ad049200001040000200201048288200008411cf614e5b284cd05cd9ba4932a24b95144ca8a26598a06d974d7e3f5db756eb3416eecdd24920824124120844920904120a208000082386c7dcb65099a0b9b37 := by decide +kernel
theorem a98 : Q 784 0xad4e9299cbfd5a7d25577e559fe28b951456c7b5fca9c6edf7e4d62337d35bda69a682c58e2b027ae08d6b74000004084148800037bc03408c645c5b8260d06815a4a79e92414ced5e824924104824904820828820000def10d823991796ca1334173c6041a0024800002010020400db29a5802a00a2317d16de426682c515f8bba748256a74104920820904104120a208000379c436645e08e5b284cd05c15a48b692094bfd0414492412169749209041051040001bbe21b0d7322f2d95d6682e0ac09838d69f080006b4ba0080a040000369c03408c645c5b8260162d1e05692c800b9000492c8201725b1000b00904065221820dd713d86b96cca7ca69a0b82b := by decide +kernel
theorem a99 : Q 792 0x92412414cde7e90b6fa49241243948448289209041051040001c3e21ae1ae7b2d94d341705692412414cedce90b6ba492090e5048249241041051040000510d70d73d96ca1334173c692090412492410410490482410414410000144f608e645e5b284f22f91782b4920a66f3f48329052dce9248241211049248241041441000070b886c35c7dcb65759a0b82b040d6df0000ca080b6b80020104010140800003408c3ec5b8260162d9e05692533a53aa4fa93cf494adf95145ca8a22190e5443707f26b1192fd35fda4b099a0b258ad253df492485add20a5abd2492082412482410414410000703886c11cc8bcb6534d05c158410dc8590c125b90960a661b820dc85902a0cfa74a44b6d2acdffd0473d96c36a669a0b82b := by decide +kernel
theorem a100 : Q 800 0x12484c2777059ccf15d89392582c1799f0525c49930870582bb2124925ebf05d5793092dbf2453492da49241041049249240869050b6924104820a208000210470d9ecb536134d82e0ad24924916c20904144920904120921ca42242241441000071789139ec35cb65759a0b82b0001307082182086c0041011040408000064380231e8358b704c02c5bdc0ac0b4be0090021020c9201c000204000440440501b3389ccec190c8649d9f8649899be90ed25d6482c9b77922b16f70ce24339926dde090481590d8649558168fc012001432488103800001020018c10040b6db33990c864464322321b21db3c9649d9924b3ab25925d64d69b4da6c92d3a57b2f3d59849451bda24a28ba8c24924924aac984926125dd495592ea49049053379fa419482893492482487290890512490410414410000713886b86b9ecb65099a0b82b := by decide +kernel
theorem a101 : Q 808 0x80080010510202410002b25b020adb0a0000102102a60e40810816c26940b101453420924c0030c84c28c19271288186242c34a34a19c34a16186242289212288248c48270b89c48adb7c4ec4e245771248006185020a2080600014014402858600014402848a209009100a0ac4ec493bbc48171389255690492b8384090821696e105096124000005028247490080080410010010596482480102a24102902c4840510416dfe20820020a02820b20000804080100082db3304c480202448200200008288288101208008cba0290c00002042054c100810816c05880b10145028b9af0964bd2490b248ea49a5aa508a85c93a485514d5438ac7553550e328a4b508a4b508006185004140a88820180005005100a16180005100a12288240141205056276245840a2f33c0b89 := by decide +kernel
theorem a102 : Q 816 0x492124b82c15d198b03724b0582e95cb7b6f908b4bf84c460ae96f972116124924b2de8be424eae126b8d924a4906d221a1647506d2abfa42a154d54290b1d923aea28a2a2ed428a22baa115d15d104904c488050a06c415d020004140420520000804080100082db1304c4804880912492130982c418aec364960b0525c17590930582c15d90924924b82ea4c24925b15d26114964b4924820484140d84900005004000800a2080000a21b2273d9692eb25c705692410240812402010010002002892000011a8d6bd56a0993aef82b082000014490080100410410010596950490010e608e7b2d869a0b17272e0e10410400000502824f482482048410b4b70829aa4804004286c04122d8010010596482480102a24 := by decide +kernel
theorem a103 : Q 824 0x920da492082082492412a934828934920904c84828820000108d1a9f6ad594f9982e0ac41000008140d84149cfc9340005301020828b6d2c5a588395c72191c8a2317d16d31e53cd058a2d716e9e92692554495d1d2b9faa934b34aa89259ab2ab9bf21b1186fd36bda1bca79a0bb9794c08000040820a16e48000204204008104145b6962d2c42c6390c8e45118be8b698c26682c51678b727492554495c7d2ac3aa966a2554492cd59558f90d88c37e9b1ed0d84cd05dc5ca6060390090b92d8010041400002002a0a008039cb6d841c88090e471288e5f65b5e61396e1e682e515c92124b82c15d82bb03724b0582c15d90931182c15d90924930574984929922ba4aac575d41b4925da16491d4934b54a116142d31d24d3514d542d346353550b8fe515d508a4b15d := by decide +kernel
theorem a104 : Q 832 0x4920aa42efe908924920aa0904924104104a248000046b4235ead0fa099a0b8534904820924920820924120820a24800005ea11ac8bab504f22f91782b040d787003200650405dfc00100820080128800000681187d8b704c1a2eee056040000205020a16e49800205040a06f01020828b6d2c5a58858c72191c8a2317d16d31e53cd058a2e716ede924aa892bb3a558f552cd4493554492cd59558f90d88c37e9b9ed0de53cd05dd7ca6924924815124924aa40a892aa2492aaa52249250b5694082846bd56ababaca79a0b82b0906c2492430810592a1b0b26436145036124954abde01514b9f8ca4496d96c8468d5a3473594f3417056926925544959fd2af7acd449a554492cd595397f90d88c37e9b7ed0d9a682c5be2b := by decide +kernel
theorem a105 : Q 840 0xb25eaf2e9242a923a926b55aad5422c2aa5e2e49d6a90aa29aa87158a9aa87194555acbb8a4b15d91d764660a28bbb498b24660b05d7662c65c21c175908b2766367590b3192db30b2cc39dfc97aed279b7dde4bcb77978618616de4bdb7ac30c6e16dc31b8deb78fc93ece490984eee0b057624e4960b0582aae424c46f70582bb21249260ba9309248a4b15d0d30ce24120902b25b04864324dec004924120014008207000c60008200b201540081599db65950c80908210eeef73649d9924b3aef25925d6436d369b4d926f6d3a6fb2f3d5984945145d45145d46126f6492492ab26125cce492eea4ba4ba924924154832908924924154120924820820a248000046b4235eab504cd05c15a49055217874844924920aa09049241208209449000008d6846bd5a1f469a0b82b := by decide +kernel
theorem a106 : Q 848 0x824b0810492482493c20830892ca85204905b65b235af55aaf3e826682e14c09000040105278f24c000900200828b6d2c1220e6f010e45118be8b698c26682c51778b7b7082082492000002892490409080a1053549208202840508297af094200400532c82480102a208924eba90aa48e8cd248942a97afdde8bd215451d74944a81b509248b7b45b15d15d49249041081249249285257af09202a40548208209209202c8248928406814124008151044eba90aa449215451285422c3218db84b4bbbd7f2d553b512ce548515249257a708121042de7c20a6a124920000205124020000a5e5c20020029964124008151041040248000041440841241032206440a4300000828815300102102d80b10162028140a05 := by decide +kernel
theorem a107 : Q 856 0x1869461a512e414b817a69adfe186946814a93c01a70572a54a93da5cacbac7b58f603cc62331fa70fb4c7c3341663beb98cd010482c204124920b0820482c2243601d2db2b2ec846bd56abffa099a0b853030000018cf635f384158efee0835b70001630104000400815b6b1ed63ca8e793588f34fe9c1edcd384cd05e69ca79a7bf78180015080039041e401c84000005420081a6796db0e7994472fb2db5309ca69a0b97c72492c160a539e3987f8c514fdf9c4cf0d92b5f2c160b9af8931431f1272c160a5399cf14d97df7d7d4cc77d785314da9df3f34e5397c62df1f82e6a4aa8a249551257bf554492cd59539ff90dfa1b1188ed0d9a682c462b492412bdfa08249208209208209051040001cee21b047322f2d9426682e6cdc2092c204124920924f0504194486542902482db2d91ad7aad57a7469a0b82b := by decide +kernel
theorem a108 : Q 864 0x4920a678774861bd24904120924120820a208000617c43608e645e5b284cd05cf18206c33800004617c20810020800003408c3ec5b8260160a630af209a54f09e20c238820a2f712400002053c610a2770a48040040840801040820b6d2c4265414c7220340c000a8400008200e42000002a10040c43cb6d8730b6091cf22511cbecb6e21394dc41728ac0030000a20a0510599381591378800b80005100a20144c00028805100a230c10631018c4028353d9a7d2ecd3e940bb82e0514372492c160a539e3dd38aeee9e16e4d1cb0582e6be24c57606e582c14a7339e2eb217dbd4cc6f6785314da9c39a729cbe31707fc17ecf8a1b0d80900001020960dd24000004124980244b2c8248008730473d96c099a0b14a7305e9249241041249249041041548609d2094512002a004235eac0faf03a099a0b99cf := by decide +kernel
theorem a109 : Q 872 0x8c144082082016545018814004141104042d50410231e8b4625c7613068340ac2cc6000084080b5b820d75c059808408000880880a036572cf2bb001d1e39e988fa7e9c9ede99bd337a668c5c56208000020a5abc20a4f7e48040040840841020820b6d2c5a5883a5c721d1e3914462fa2da6334d058a30f1711e00000027ae00000004000db6d800072058c0e40640e708f7bad6184f1b8dc307d887904d2a788f10621c4105a178512620ae89200001029e308512385240200204204008204105b6962132a0a639101a124924924815124924924924c151440a89248155291249285ab4a0414235eab561fd04cd05c29a49a49551258774ab9eaa49c512aa24966acab0cfc86c461bf4e3f686cd341784f298180002102030de0835c7000420400020220280db2cf2bb01c8b18e7a623e9fa717b7a613e99bd33708e53 := by decide +kernel
theorem a110 : Q 880 0x2492ed215491d59b74b5d52150aa6adb50a42ad629ab6da6b16a6aa1753cb3550c258aea49249240a89249249249260a51440a51248155291249285ab4a0414235eab5635d1a682e0ac2a30c02a100072082ae0a85425526000aa540206db09950b20108d7aad46a34d05ca2b4924924815124924957bd24814a2881c67a5224aa54165a4942d5a5020a11af5631d6d9d1a682e0ac2cc61861a0585b1e170baf3e0b3c34096693c342e170bd216b0cacbb6db62fb9e988fa7e9cfede99bd305f4cd19b8ac2a30c95c7b8586085afd5555c82c15c30552ab2b0b550cac49e5959762df6c846bd56a351bd3dc38cbc56251869461a512e414b8bfa69aefe12e1a51a052a4f520d382b952a549ed8b7cacb9d3fb6c5f62bcc62331fa737b4c669a0b318c9cc668410482c204124920b0504090594486c53a5b6565d908d7aad589f469a0b82b := by decide +kernel
theorem a111 : R 888 2 0x30048004080070000810240020220280db1389d8024120924466fa8da484c905938df272692497692c6ba4312e9042e1fd20a3a9249041090249248e6120820a15bd2082410487681412400415084 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (A (s a0) (A (s a1) (s a2))) (A (A (s a3) (s a4)) (A (s a5) (s a6)))) (A (A (s a7) (A (s a8) (s a9))) (A (A (s a10) (s a11)) (A (s a12) (s a13))))) (A (A (A (s a14) (A (s a15) (s a16))) (A (A (s a17) (s a18)) (A (s a19) (s a20)))) (A (A (s a21) (A (s a22) (s a23))) (A (A (s a24) (s a25)) (A (s a26) (s a27)))))) (A (A (A (A (s a28) (A (s a29) (s a30))) (A (A (s a31) (s a32)) (A (s a33) (s a34)))) (A (A (s a35) (A (s a36) (s a37))) (A (A (s a38) (s a39)) (A (s a40) (s a41))))) (A (A (A (s a42) (A (s a43) (s a44))) (A (A (s a45) (s a46)) (A (s a47) (s a48)))) (A (A (s a49) (A (s a50) (s a51))) (A (A (s a52) (s a53)) (A (s a54) (s a55))))))) (A (A (A (A (A (s a56) (A (s a57) (s a58))) (A (A (s a59) (s a60)) (A (s a61) (s a62)))) (A (A (s a63) (A (s a64) (s a65))) (A (A (s a66) (s a67)) (A (s a68) (s a69))))) (A (A (A (s a70) (A (s a71) (s a72))) (A (A (s a73) (s a74)) (A (s a75) (s a76)))) (A (A (s a77) (A (s a78) (s a79))) (A (A (s a80) (s a81)) (A (s a82) (s a83)))))) (A (A (A (A (s a84) (A (s a85) (s a86))) (A (A (s a87) (s a88)) (A (s a89) (s a90)))) (A (A (s a91) (A (s a92) (s a93))) (A (A (s a94) (s a95)) (A (s a96) (s a97))))) (A (A (A (s a98) (A (s a99) (s a100))) (A (A (s a101) (s a102)) (A (s a103) (s a104)))) (A (A (s a105) (A (s a106) (s a107))) (A (A (s a108) (s a109)) (A (s a110) (s a111))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk B p11u2d2 p11u2d3 890 11
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem a0 : Q 0 0x28a28a88a88a88cc5751198aea23315d145318a88ac8ac5751198a7b44662b86e33a5a22b22b23325bafe292c56d8cfb68a28b82e29ed119a27b44668a8d129a24b446689a88cd1518a4b258af5061f505fe1731f58767092c1772596e060b796fd70381c0cb60b3c0dc375dc0dc57d6b6e7382bfafac96e2bd2e07036dea4b715f5715dce78192dd7fd5ce7c1e20aba24a24a24a2332414f472648ad1051c93413f04ddbef25170bd119b85ee1bb7de2b25d874412f70bdd8747172ddcb74466e5bb6d151e22b47078b9ce8a8d468a8d151a2a345468a8d151a2a345468a8d465345464b715d1518ce968a8d4609392c11f723f56e47822e4b705c10f705dd1fd58adc17041f5607f81eedebead46077dac56e1bfaed6073b86ff32581bff351d2fe62b705c96ebfa8d474b51c02ea3ada8ca6a315a8e96a351d6eb7081af0c30819feb031e1e5c205fc2e47c6f5767e070381816f03f5c0e06a381b7af0386b70d6e185bf784f70351815f0d6d475ba5a8e1ada8eb70d6d46a3c40a744944944944a64813e88cc9025d1023c93408701fdbef25170bdbef01dc929a23370bdc374406f70bcd471c5368a8f1c9a2334db6d1371739d145151a2a345468a8d151a2a34546a3715d15192dc5745468a8d46692c0676dba4b746602f8cdd717c6602bba6809e023b7afab51807f6b15ba33a5b86feb25fcc0376d8cc9633edb6eb6a351a8e96a319d2d475ba5805ea3715c96e2b92dc57715f1009d125125125924b449472648ad1007c934017003dbef2516f5dc2f70dd170bdbef1593934400770bcd471c497892f14da2a3c45689b8b9ce8a8d151a28a2a345468a8d151a2a35194d151a2a325b8ae8a8c674b := by decide +kernel
theorem a1 : Q 8 0x8ec76490982c15d81b15d81b8db8e92a38e92a38e8ae8cc23f92582c15c372dc10e2bb126efac982c15d85b15d8bb24927571762ba4c0c929925b15d24d14514544544544662ba88cc5751198ae8a298c544566d64b158ae8ae1b8cc1c74456456466292d1198adb44662b6d1451b58adb44668b7ae88cd151a253449688cd1001d119a2a315d77d64b08ddb6e92dd19845e3385fdd19844ee9a10f842edebb86e107840f6b07fddf592dc37067db633258cfb6db07dc12f6f5ed6073b6c674b6f5eb6037e4c9633a583de6bbebf5c7603cf2492c160b9382b141df86c075e3b2b7af1d15471c3715c37b58ae4073e582c15c3789377d62b86e33071e582c15c3782b14f71ebf70bea66370de40c570dea70370bca72bb9e2b86ee179b2ca892892892c975125125925b47524b72cae3fd4ea6debca0dfb96f298c56496d125cb037992c978a6d125cb0347596068a28fcd185125a30a23347e6892c674b4606a3715d1d4674b4606a3715d129a37b449689a28a28b88b88ac8cc5759198aeb23315d14506dc1af171159198a0d3b22b1726c833e29b8e2d363319b23315b6c8cc56db96ee5bb233c5a8d3606f8adb64678b6fdf129e22bc4037c4d646633a5e24b258ad9198cfb7892c96e2bc90971d92582c15b71762eb1771c378ec753e4b05828ae2ec56dc81bcfe70962b6c674b9a92fd62b6c674b9a92fd69b89b198cc56dcd456dcd5cb779e2fe72115b6f385365397062b6d366c90971d92582c14970b6292e16e032f1d92582c14570b6292e1b8a8e12f1063e12c5258cfb72c160adb19d2c525cd496e2be38e24b9a8a4bc6078e4e5c18a4bc4d := by decide +kernel
theorem a2 : Q 16 0x1a86ee1b7eaeea1b3ba330d7c661abbae2f864e17f858ebb0a9c297095dc5f7466113869febd7519ea33258ce97a868e0a3eae0b820fa8ce97ad6c08f258cc0570cfdd9774d717e12e03cf1b71d24971d14670962ba33c9c92130582bb036e8ac5746619bc92c160a2b81b15d86930582bb0b62bb0b64924eae2ec5749767c929925b15d24d9248a38197cb0582e4e0ac50c9e1b1d76582c14572062843f2072c163a9e2bb5f20629ee40e56f5e12c519c0c7c576bed62b99325e4c53d8cfb7031770dc30f04fdd6f74fc0ff90314d75be0604394e5158a027802e6c763b2060f24b0582e4e0ac50bfe1ae3ffce6ac2f751c7450bbc674b90377d6285ce330b7e40ddf5c75d942bf82c14561278ae40c5085e40c1cf36582836f0576be40c53dc81826ee3fdcc0f790314d71fe0603f94e5158a023801e6cb2cb2b8fe16bcb5325ca167dce531e4e51598c2c794d9650afea7ab74c6e1798dbd79606636f5e581b8ff2d4dbd795b60d7ca636f5e58198cf72c0dbef6fbee6debcb0331b7aedf7c0cc6336fbc2b731b7af6b15cb0351b8ae636f5c674b9606deb855edf794ea6e9b98dbd76fbcd14514544544544662ba8e4c515a21538a68a298c970bde6f51b22b15d874420f15d8772dc5c4564662b6d9298a2b44d1416745144668a8d1518aa345468a8d151a2a345468a8d1518ce968a8c96e2ba2a319d2d15192dc578ec0a7e492582c17270562852f0d8147c75c2f6f5e3a2850f6b09fe40ddf58a13b8ce97206e1bfae470be385ef37a8c515c818a103c81cb0582bb5f20629ee40dc2f70bdc2f03be40c535c2f81b85e5394562807ee179a28a28a6315915909bc515b23314267b584bec84ae29a28a12798c564515c372dc10ecdac960ff8ae1b98c564566d628ad9b58adb64d15c376fbee643b58adebb36b1546cdaee6debb7de03b98dbd7646663091d9b5b7de68ae1bb86feb := by decide +kernel
theorem a3 : Q 24 0x491d75182c15b71762eb1772451c103db6203cb05828ae2ec56dc35182c15b7351759aa24b84b146703ff15b633a5cd496ebf8ba8ce973525bafe8a28b91f2115b68c2894d1bd8adb44d81fbc749f9c7490fbe3a2ba33a5c0dba2b15d1987cf036eb98f2475d24970582bb0362bb03724b05828ae06c5761a4cd58b0576422bb2124927572115d26124a6496c57493656f5e54492592eba8dac94496496c962b475b586ce496e595c7f0b5c94497287be4b0f5d194c62b24b6892e56f9d195125cadb25d2f195125cbb347597668a28b91fb3045d185125a3092c0bf44668879e892c66e8fa37b51b8ae8ea33a5a37b6d878e894d1bda24b44d14514546d64936b7d9d1198aea23315d145b98a88a88cc50efd9158aea23315c1f445c4544662b6d1198a4b4466292d145119a2a345c1715b688cd1723d129a24b446689a88cc679344964b15a2331980ae892c966c70de053f1b71d243b78e8a535194e0add791c50ebc674b8692cd92426136b7d9c5c9c158a1afc364960b0515c498a117c49930582c6e0ac5bdc05dc9249043e46c53498d92532456280be49a28a28a88a88a2ba3341a233739c35715d145318a88ac84de2ba88cc50e9d1198a6a22b22a233149688cc525a23314968a28b82e2b6d1198aa344668ea894d125a233454688cd134575d36073f1d8db8e92ea8e971d243978e8ae8cc38f9038790925c160ae8cd062bb036e9b24b05828ae06c5761a4c160aec2d8aec2d92493ab8bb15d25d9f2409f24b62ba49a28a1bf8a2a36b15115119b9cf9315d15d19866e28a63151159158aea233141df44662b86e88ac8a88cc525a233149688cc56da28a2e0b8baa23347544668a8d129a24b44668803e88cd1518aeba2b := by decide +kernel
theorem a4 : Q 32 0x1362a3a6ed21b7bf8a38a3890c53fc4664314df114bd134527b451f398a2edf7e22878a0e27f90f11989ee7b13bc4e7137cdc6d72ddbf7c6d4d9cf16fdd3743c466dfbbb1e9bd44d7edb96ee5bb96e267a6dcb7f9b96fab96e6a6d47892c978892f89b8a8f1371518ce9789a33edcb2ca4b97578a38ea8bb8a38cb892d12dcb6ca73a9cb53131e577194c7298c4bf94dc7e72fcf1d7e7db94f64b755f1b6525e2dfbca4b79fce5d5cb779e2e531fce551e24b19896f8a8f5ade24b25e24bc4dc497892f512bf577574677b19ba33edba69ecf6733d9ef06253893ee8cfb67bf5ebae0fb7af6c667bd6b7dbc1eaef7ea33a5eb5b125c9633a58ccd496a97692d53b8ac659aa2dab51cd247b47bc518d4123d1ab55ae233c1db8e0d37ae0fb71b7292f9c1ad5a6d3c5a9aa87119ad71c71c18cfb7892f125c90671b723228a28a338e8a338ec95c95c8cc660b2b87b14670f7257256caae0cd919aadd7f83387b19d0dcb789b95c16570f628ce6b8e228cf1258a33c4487646633a592c47f6dba4b746623b8cdd19d2dd34f67b3d9ec46f3ddadd19d2cf7eb2592c667b19d2cf74b3d9b4b519ed474b3d8ce967bada8c9633a5a8cd92b11c92b7af058292e16c5d616e4960b0515c2d8a4b8938a38eca4b9ab14671de7149633a5c2dbaf138ba8cc22785b75fff960b0525cd4525cd71c7125c84525e30e2539766292f13608cf1da988be22b889f1d111c43f814f8a21b885e213c49bae638a20f8cc417893079cd92b11c92c160b9382b0e1c56286ee1bf86df0d9030796386e2c14571262846f1272c160a5382b14d80c382af5331823f05629b53035c0a729ca2b14067009cd := by decide +kernel
theorem a5 : Q 40 0x120d3f2d8db919828a2cae0d2e28ce3b2572bb64ae4ae33191a3e43dcac5ef92b92b66d92b15ec792b87b959cdd6f89b82cae1ec519cd44ef318b2b82478a3383438b2b65ebf1466c8cc67f19dc66f199f5197f5195c64f191c63f958c6e3179a7b189cf6733d8c3e7b185cf63078c0e7b3d9ec5df3d9ce567b3d9a7316dcf62c79ee574b3dd6c4e712fe57db17fcd95d2debf353ab5495ab54855243da351ecf76a3da745c1a3d8a2fba751ed1ecf67348542a87b958bde8f68f62da8f72568f6e07a74fd43da8189bf2c3da361ec576bc5145198a5bc45c4564662bac8ac8cc5745b45179f9171159198a7b645645df14dc707ce0d37ae0eb6c92c519b4da6c8cf9d5362cb8315b78e38e0c67dbc496c8cf125e24bd4d6466c8cd25aa7536d3a90b2484b45b47b4ea3da3da42a1543da81a3dad5378347b87b19d2d12d1ec519a3d8a7b19d2dc0f58b3da84b5aa6e587b97670f6292cf6e2bb4c5d769e0da6defb4d169a2d319a37b798b9ef3171d18db81f6b81e73703dbef69b81ed319b81e7b16fdc0f75bc5b7703cd69e0da78369e0da783698cf076b4f5c1f6de7f3703e86d3d706e5bb4de78369a8dcb772dde78369b7eef3f9b96e4b79a8c674b69b7ee3316bdcb751b4dbf7c58b4f8b735ee7bbc5ecd14da29bd9dcd3633b9ba9b705d1d5ba7f6dcce6e9fdcdcb774fdf5f167ee6faf8b2f733da6c58f74fcdc5b9af8b6fdd376e2ddef4db7ef8b3db9af434d8cdbf7763f167b77bc58772df16ef7e2f5d9a6dc17c5a8dcb7133f16e5bfcf17f34dbbdf8b3536a395d2d36e0ba6d4633a5a6ddef19f6e115fe185d0f84577f58adf0f2e185c8f8deabb81c0e062b3fac55f5dfae070351c0dbd75dc35badc35b86b6db875d5462abc35b51d6e962a7c35b51c2a38546a3 := by decide +kernel
theorem a6 : Q 48 0x11ed6a9dd6d5aa74519a760cd3a927506dd6f7d215491d19ba0ead47348542a834ba352ed2ec52da763a9d4522a2ed2ed1463a8b71d15d495ab55aa1d5d215490f68d47b3d9cd2150aa1ee56313a81a3da3d8b6a3dc95a3da3dad4519a1d3e4ad36d40cf66b81e9d3f50f6a06293cb0f68d87b15daf4ea7521d1d1cd6a90aa487b46a3da3db81f834e8a334ec3dcac73f47b3d9cd1ed0a851b1d43da819ecd47b47b145e747b92b47b703d5cd43da818a3f2c3da361ec576bd256ad50e6e96a872fe54961ed1a8f68f67b39a3d9ecc68c6a1ee5630fa81a3da3da3d9eed47b3dbcafcda8f72568f6e07a74fd43da81f233439398c59747b87b19d2d40cf638f8a2f5387b46c3df2ed78a28b68adefe22e22b23315d6456471714d16d14e6636fbdc0f3de0d9159185c535a78317078e0c5c1b233c1bafe2eb83edb368b4369b4d919b4f572dc56706d351e38b383c5bf76467892d9c18cfb78b7efad6d911bd9353ab5495a9bdf4855241c3d1a8f67bb51edd39a3da7453d8e0e37fa761ec6637ba819ecd47b47b49c0f3de0c550f6a068f68f62da8e72568f6e07a74fd43da818a1f2c129d1b0f62bb5e28a2da2b7be631591591bbc5646628dce36f8daec8d9e29a2da29cc6c73998c564515d95b23078d1e3038a698ed1612766d14e6cbb0e2d0d995bb0f68a7b1afc6b716fdd3f7d7c59f159165c5d593456f5c50713fcc6c8ccc6357b224f98cd66d6c9acdac674b64d7afcd4ea7524ea707d215491d41b4eebdb47b75e8747b4e90f069d8e8cc6a741b77d68f68f690a8576570f6a068f68f62da9d92b4eb81eae6a1ed2ec872c751b1d15d := by decide +kernel
theorem a7 : Q 56 0x11ed3ab54e90f069d14669d8e8cc7d7493babcbeb542a923a836e9ab55aa42a154d542b55a8a5b4ec753ad35735355090e58ea2dc745751ed2d52ef56f7d3bae36b52525cd6563b7a2dab51cd0e6e96a87cfd47c7c518d4197d1ab55aad61797d6baf6f1d9ad636d12da6b17b353550e2334de0e0ce56dcd4674b50ea3dfe38cd543097892c5145198a5bc6d7c90ed7ab22b23315d16d14e7c8b88ac8cc51edd9159195c5371d98bb3c6d1466c8cd56ebf8ba8cfb6caac519b4f96467cea9b159d9f2e47e38b233c4d6467892d9198cfb7892f5adb23364668f6b557bd6d4df3bae83ac1a7451ebe3b2f633eda49baee3a4af69bdf48876bd45907674e43ab51cd2150aa0c9e8d57b57b16f72f71c8f943451464bda8da288b7b51b1447716372419c76464515d198a338ecb61ce46632377c146707a71464786c6dc6db2ab833655706628cc66ec7cd467db79c4dece0a339a8adb9ae388a33c70628cf1258a33646628cc674b646633755e0f3f1d8eebdb8e0fbb4379bbf31e5e3a43c1c74574663c7c0dbbcb907878ec707e525c160ae8cc57606e5b0e72c160b0518fe1b2eae3cfe2bc5f1d17771d173de77382eae2ec8629fca2bb296c574576483376d8ec95c660a2c7466e83c95c95c8cc660b2b87b14670f71b71b6c92e0cc519c19c75d6f7de7137056dcd4519cd71c4519cd4519cc18a33646628cd919ea3bfea3bbbadefea3b7ba331d9c66e9ecf67b3d8e2e3878d9ee8cc6373dfaf5d467a8cc96e9adef8b8fab82fa8ce97ad6c52f258cfb63afbb2e33a58ccd := by decide +kernel
theorem a8 : Q 64 0x820820920f2010a8280201071c402390500402010a82803c804620a21569c20a4610883c89414406d30500c0748239e6511cbecb6ca43bbade1394d341728af3399041e41c305721860193991ca25bc998413b104e641c711ce1ca219f2008970042ad384140847040203698280603a411cf3288e5365711e539b8fe1394d341728af9e79e667cb4e1e486f979979e79219f1e65e484f9790db4f969c3cc241ff32f38b7ff8c38e38e32aaf1217e525e25bc5bffc4d6236f5fd131ed6f5c26deb9a682dbd7158647206000542000079071d886473890be13308e65215c3208200e71213c20892000150802064de5b6c39e6511ca6cafb96d70bc2729ae1782e51580061886261890ce00108f8620fc4c32239c30c88440a8e003442203440789019203191471389c4466fb8dae5b84f137137120df115a3d88d6a9d47b42a926a976ad47348542a833fa356baf6d3ae905eb547b14669d378338ecd46631ba5dbaf5bad56a2dab58334db69ac5a9aa85372cd51b096292d5a7bb5399ee9cd104e40f902e9d203c8075a8a3ff8fee3f7a760fce331f7d24f5351ec46ad4defa42a9078783bfa355a8e63a39cd23d8a85506771a7c66f46ab53cae2da8e72d543175d0b4ea1a857f151e58257a3608fe29a92775797d2154935747774bb56a39ad51ef5eda42a154199d1ab55a8a335ac19a6dad56a28ce60e0ce36d2edd35a6b16a6aa14dcb3550c6d8adb := by decide +kernel
theorem a9 : Q 72 0x21867000000c61040a370c820800028bc0416242209088040211244056d91d91c88451c4466fb8944e9ba1e213c4178e4f1229c10412182c8208040201a9840a04a1f04c60942e0804020a0f0420500c905104828824144028844104821125d0180c06882034406884514d88cdf536503a6c4d772dc269b05a6ca69b25bc864ff92c924fb924924b24f792bb649e7277f16494de24eba6c9d5364a28a24a24a30924aac926155924aad564924b55f2cd62337d133ed51f0d460b519aa3225c86f0392c92492492c92eb24e7b4da78b24a6f1271d925d4dc24a28a24a24ba8c2abe5924aac924924d62337df9daa3e1a8c16a329a8cdc49bf44944944944926dd126bc9269d1267c934997263dbef25170bdbef261c94546e1792fedf792ee4bbce8e38a6d1c5151a6c96fc4dc5ce745145468a2a345468a8d151a24b25a2a351b8ae8a8d46692ce4af92ae4a7928eab24fc93724bc92741923e48b921e6920e47f91eeef3a8c8ef239c8df235c8cf231dde7f5917ee73916e457a8c8a7227fb6e73d6d46a351912ea3519aa3ada8d46e2bb8aea3a5b8aea335060f219dcf4c88f048e66644384486c12391cca43f86473ce000542000e410790391c84000005420081a6796db0e7994d94472bee5b6a61394d341728ac723905104e24120925561121b04925b04818001925c8708324800e007210000009080206272db6049249a4c4e5f51b4909926926922b := by decide +kernel
theorem a10 : Q 80 0x320b6f03000000b6708204b5f071d886426f12a1c32082004d92136026c200020040adb26f64de5473c9ac46e179ae17bec50fb5c2f09b85e0b70bca6e1791de0018619c9705abe24169f8968f851002cff0c026f1c289892f0c3620a2fd88470a200c0603c463b10480f101e3b1c713b1c5bffc292ee171259ac46df7fa283dadf784dbef05b7de03bb7de59bb7de473965e593963e58b961e432c1caffc4af72bbcae72b7dc972b5cacf2b1cabf2adf14de29bc537094fe537a6ca5f28ff12abf1283f1c71275f1c49c7c71c5bff6fff1c496543b98e6b119be89ff69a13341655394c987237c32190300000050820510ce2432090c83800026f110200020040adb33b33950cb2488c935c2f75dc87692132416494c9235c320a9f03000000a9708204a8f04c7b10c82426c26f12a1c32082002404de253f809b27500020040adb26f64de5473c9ac46e179ae17bec4f7b5c2f09b85e0b70bca6e1792fe00088c48670c19c82a000f6c414ef8629bc641501924e18641145144908928938904e2413912e824987124a22337dc6d44d44d4416894d122fc0030c431890ce063c288014cf864464426f14be30a26011470c2845174060347120324068801a20347228e2722494af8525dc8931bc4466fb8dae5b84f1371293f129e245b820824304904100804035308140a6c1c41291c100804147e0840a01920a2090510084510084414030180d10406880d108a29b119bea6cd4d9cdcb709a6c169b29a6c8af := by decide +kernel
theorem a11 : Q 88 0x317cc57159159313d566238ac8a1b31987e61bb22b26178ac8ac86c52f5cba72dfc564b6764a9764c663a9b3536596593594cd71337d14fed3426682c9b74180061860c8649740c30ce4b8c485890f33e1861850b121145144908928ac4a24e249444704ffb8da884d105a253449af44c274924856640da4912852b5d47524d2150aa3aa12512bb51d509248cc466fa33b5b613341633c98ccc1f043054fe24338904824120902b260b80607e009009009028649741c0000acf0104000400815b6676672a1964935926b37d21da484c9059253249a74603a49a5da0dab1b41b6636927096836917fe92a5fba64bef50be7492aa28955124caaca659359acd66b37d14ded3426682c09715820820824825ef80402012f5c205038e2010082b1c108140100948e01081450bc23105108829b18828844ba0a2f3cbc70180c064f382036980d51cf26b119be8a4f6977e5db9a13341604394c997241f33990412ebc1c30c3174e1640327320b9f2557b105cb92abcc844eb918e1071c416ef8020abf2cfcab7c1028020a670402102806030193be080da6035473c9ac4669a6b88e28f9ccd099a0b01fca64c791fe000c32e3c624170f8605bfe41500b77ccb386c46415018d88470c320a80c0603c400f101ab8918ec71275c13912e8571876389ac46df7fa28bdadf784dbef35bef05b7de536fbc8f7 := by decide +kernel
theorem a12 : Q 96 0x4d0f0ce341ccff33dc120905b7833bdc97339c320cdf25f4f08a9f4984d99af80000061f98ce61b841181e5ff820975e026c00593808200020040adb13ffb3c0f951cf269a6b119afb151ed3426682c0a729937e4afec09248c30cc859020824e333c9331c618163f82c86008c1028139104e44139145c1708977246368a28920a24a24824944d66fa9bb5132fd109a20b44a6892ae0cb70ce24121924caf0482432212e84c86c00492412000050820700002c5c04100590080102b6ccecce5432c926b24466fa436f7c909920b24a64929e3100138927223064930bf20a925fb80c32e3c624194e4993f862c3c641544624224aaf0c320aa28a24924fb8449449c48249325f12092557912e8249323f124a26b37dc6d45d689a882d129a24a38006440645c19c286492fbc0c30c48799f160e31226188631211c3122228e25125124224a24e249c4e249321f0a4bb892636888cdf71b5109a20b44c7f44a68927e0860b6f05104e24120902921b0300032280286420700002bfc0810001002056c4e276271209249349899bea36921324d24a64926e001860192741092f9c0c30ce4b8c48799f0a1618618908e14245144918904a24a2b124e2712496f425dc2924b444704ffb8da884d105a25344c774492f06378671219cc92ab0482412018cf80240019244081c0000b570288100010c831880adb3399cce6432c926b26266fa43b4909920b2409f24927 := by decide +kernel
theorem a13 : Q 104 0x1245b41b4836aa89250a85285551448c2a14636a18ea8518522a18ea45145228b6c467bf4f66bb9ec5873d84cd05b6c564335bc96492492d921b24925969b4f1671359d98494de2c928a30a30a2892892ab2612466492492ab7796496c955aac93588cdf7e76a8c26a335466a8c5690492357c241bc95355c2c48514353c20920905840824924160a08120b0890c69ba5b6565d91a8469f6ad4693a099a0b82b50a49264a7636d24bb492ad24d55144976a125449125b50c7546d3a9564924b94fab4493a9acdf75b75351f5099a0b6d8ad2492ad24d55124942aa8628a150a8555124ac2a18ea719e12d438ab8c2b1c4d6233dfa7bb4f669f9ec26682dbd71590cd3725924924925d25264b33b9de2c929b25d4dc38b24a28a24ba8c24a2493092ab2612556492496c955925b3588cdf7076a8c26a305a8cd2f518af5349f577574677b19ba33a5baee39ecf67b3da8cf76b74674b3dfaf5d467a8cc9633a5eb5b51eaa3a5c02faeb5ba5a8c9633a5a8dd9719d2e9613666be03100006308204100005978082c4826304864121904831b268f844ba13268b8001002056d887b10f2a39e71119bee26b4ddb884f105e253c4967 := by decide +kernel
theorem a14 : Q 112 0x237bd06d42836c86d56f23a0db31b41b81b779683691bce9321b2da6540dba92e545132a28996594c93decba6b76266faedbab099a0b74574d34d34934cb4b2e90690597482a954e32d3483482f3a4194aa6906979834aa0aa5538d28828d29b071a5544b60ac75a523080e979d2ab2c064f3d20369d2d33588dd3ff5d3fb5d3f377dd3fe19a0b74fc0ff74fcdcce669a5e74ea59781c0b2f02b2a5e64eaf320327620bcc925e64184bb94b0d38cb4cc0d20bcf9d7033166d3e54d209b2f4834aa0aa53ce101d2f3a556580c9dfa406d3a5a77311dccd74fdc47b99cee7c334177303dee668644a06199630ccb19054bce9c76219c9bc49619c9bc4961330d34e1912726c64d858034e0ae54ad937954de4dec9bc9b3588dc2f35c2f7dba7f6b85fc370bc16e1781dee179b2cb5396a66ebca6397125ca4b3186e579bcf5c65c5378cb0eaf394d8f79e2f387179e3892f1c6125e3ae38938f8e3892c97cb3588ed7e8b3f6daf86682ed66e7dacd924a99b8f0c70536fe0aec36dc966d7c86d3cb28a9b164b0582c1759092dcc7c71c6624ebca2bb89b3e6b11dafd165edb584cd05dac576b341041041b9828b04120b22e60814180826cb82080c108829b06c782050602080c94402881414406034412092892c145101a20301a20344120a24dec0a4ba0a2896d362337d4dda9be1b96e6a6cd874d81be9b3555552daa8aaa96c99495cab0aaaaaaaa8ab2aa8a30a31b4514514517514518514496233dfa4b35fcf74325f0cd0592dfaf := by decide +kernel
theorem a15 : Q 120 0x6673203859cce03cc3cc3cc3990ef00e7649cbf9901cec955ec4070955e58c203273203c7101cef00c060380340338ff00c06039d80c070068060301aacb0180c060301b4c07c9ac46e079ae07b88ee079cdc0fe1b81e0b703cd04dc57b00f30f30f30c5d18672be01938e4fc4e470180ce3f01e01e018ba667101e0180c06280e00f00f101a203c7101e20301e2032407880c06480f101e38938e03940648ae80f194e373588dbeff45bfb5befe1b7de0b6fbcd6fbc56df79c5f2484c160aec0d8b24959160aec84584a22a22c249261248ae925b1988cdf4676a8f86a3058ccd198ac00430ce1861a05809d8640603c30d02c31211c4847224aac2461c030180f401a26101924e451c8edb2391c446e07fb89c4ee07d0f1e1e20bc4dc4574bcc33a5a99c3e09c48974a63385c33a5319c1e1321b12cb869461a512e414a6f3d34bcf0970d28d0295278034e0ae54ada5cacb89ffd9e07c6b798cd3188cc6fb169ed31f0cd0598c11f319b292e5259749705d92756cba4b21b7596cb265d592cb319baec98cdc794965eaee6cb2652d92cb249381c925ca72592496c96f23924fb92493b3359beecedd99a682f6608bb82e68944a8a209c4926ff82712492c13892750890d8186646649cc8cc854ec30d28d02c01470272456c4e249c4ec4e2493498998fd46d27864b8c9043c9365949649d5b24b24b21b0db2d96cb64965924b94c66dfca4cb7365932c24b2c927564930eac95d92492492e92f97b3119beecedd9f0cd05eccdf7705cd := by decide +kernel
theorem a16 : Q 128 0x4912d3a9242c9212d16d1ed3a9242a15425a81a3da25e2773a25a42a1466335a92dc57c5624b5096a078cb09789a292c96e2b92cedf6dba4b746676b8cdd199d9ee9a7b3d9ecf67639ecebf746675b9efd64b3d8ccf633a5bb1e4b3dbafeeab9c4e7b705cd7f3d8ce967bad944e4b19f6ceaf3466eabbaaf0b9d8672cdc273a9c13890b3cb325c87096693cb33a7ce970c84dacf0c30d02c0e7f85c2ce67c13786812cd278610b85e90b586565db6cf03ee7a66f4c47d37d8baf6f4f87d305f4cd055c5627619c4827324c6c139925561121bc4864061924e2461a05822f61868161916ca2d17a22d321b1d8cab3b6d99cc926b2446d3f5a6def93c3241649a48ad429269768364c6d06c955a49c25a0da492a934cb90ea249551444a8922492512486cd61b3586fdbdda1b09dec160a78af6472391c88ba66491d8ec7791c88b930ce57c8939668e1d8ed1147691c8939145128928a24a24a28a24a24a24a24a24c75124955a22337d79da8f0d105a26a39344e8f07438671219cc92ab04e24139925561121b00e7fc31230d02cc928bd861a058608b45e88b586659db33b339924d64c4cdf45cfb49e1920b24d2456038580d1603261673bc2d170b45c2e22d0ed1603c710180c060301c01a0180c06030180e760380353b84060301e2034406880d360384ba0349b8407880d101aacb0180c060301b4c07c9ac46e07fae07dae079cdee07f0dc0f05b81e6827e2b := by decide +kernel
theorem a17 : Q 136 0x50a49d5544916d4292692aa2892ed42a96d431d51b4ea2daaa28886aca5b443e75359beea79beb6ea1334164b15a8506d50dc2f23a0db21b8df2d06d24952da8924955144aa8a26556532cba6b7447afaed0f5099a0b7456924928da4836924114844924920820a0492490410409481290514480048021b2273d876bca1a21345c705692851e5e92aa249285551450a8542ac2a18ea735e12d16d551453b56585146fc9ac467bf4f67939eed3d84cd05832e2b00412000010200412400280624408931b10415d0a4220824420bb0991c8c002088a2317d14ec71687884f13453451580209000008020a1e3e209359200005362203bdc4104120916da582440a2f010e45118be8a75f8b433184cd058a2b14f170010c33800150204009d8641040088102031211091840201420280a8ec8e472391c0221108e223703fdc4ee74dd0f109e26e2787e22b219e0e4b2492496c925d64eff2599dcee76c931b9d92ecee13bdd925145185175185144926125564c24c6c924984955925b3588cdf7076e0c27833706777831e2b := by decide +kernel
theorem a18 : Q 144 0x12492492481512492735d250a4a14955528a1f8e924a149240a0548955529120502a440356940828468d4fb46a39a09b81e0b82b9249241041205143efe492490412294bce410525c820a4b8a4220828824403a4179c122051f80872288c5f4534539ba7e13341628ac53edd209247d78408610429f4e105350906c2490000102091f2e920100004124980244b2c8248008730d8238fb96c099a0b14a70f7747cfa0da8506d58506d98da0dc7506d23e5d06d2a5b5147524aa8a25544932ab29965d35bb1337d76d5d84cd05ba2b000c30028400144030085000a2618014410501820505000513602e440b9102c7722896d911b3eb36b7de13c4d64d64a6c9ece92490a8591d47c7ea7c3a5aa42a15242c93158a9aa871963b2b8ce6b11cafd95db2b099a0bb58ae567bf92cf77d5dd5d19dec66e8ccf6f77967b3d9ecf67b39eed6ecacf5f3dfaf5d466db19b6dc57a58cfb6ec7a8f5519ed474bd6b6a3258ccf57d6b633a5d2d247a7a483692412a7a3a40869050f3f4924924104104924924120820aa40f074828a240054008d4234fb476faa1a099a0b82b := by decide +kernel
theorem a19 : Q 152 0x30c00a20140144150af005150a7c3002882a13e20b80828005105425c0603028388363c014238a5fc05c8478174a0515dd2ca843b22367d66d342669aca00ec8ad941fe4924904104884924a5190445d90415d8a43241041221050082a080301894aa0c0020c8a2314d15d7716de426433453ffc5c9f3c92c924925b64364924b3cf2d365a683bb3093ccac928a30a30a28a3aa24aac9849249bd924c6c92d9252b924b119be92edf984c968379a0b258ac5145171171159198aeb22b23315d145419f9171159198a82fb22b282b8aee3ca6c663364564664b35a6d36467cea9b165c18adbc71c707f3edb233c496c8cd919a09e823eaeeaea07f7b19ba3340ddde5a05e813a03e80bba6f83403d0073ffcff73fbdd7adf5d46783adf6c66db199a7f3e0f066c3eadb375ad949e41bfcfb7db19d2c66eaba4926920da4a14954a9fbe903734a287eba4924924815124924924814a28955529120502a450b56940828d4234fb46a39a099a0b82b41b0df2d06d24955124ac309f9ea190bbcb50a852aa2895509692c55c5638ba2374d3dbedd399ec26682dd15a4924aa8924a1554512aa255475453b55e68a47e5f377cdcf7e9eed3d9ccf6ea79a0b753dd4f := by decide +kernel
theorem a20 : Q 160 0x116d24d2ed06d58da0db31b4938ea0da487fa5da54b69943dd47524aa8a25544932cb29965d35ba6b37d76d5d84cd71ba2b92492410412212482082452110020a820941440a0a9db9ae20aec52102c80301894aa0c0021c8a2317d16d150efe426e079a2a05e28ae492492482082442528c811900b249032e082440582505960a805900603129541800439144629a2b88e28bcfc84dc0f345409c515c9221cecb886fc160b1972770962c65a1af2770525c150a793b9d8acb365e14ce4238b29ae2669a6b88e684cd35067407c1b71580052cb191130d885700196cb435e992e1a50ab2e1c291a508b2d0cf02cb800c07a5a55046144ef4a2ba1565c385136cb34f911f3ef36f213e4d703cde501706bc572492482082442492425d2cb904150c79248208289108010541006031295410400872288c53457d8b6f213703cd1500f145724924904104884924885f865c811900b2492065c08c105740b0020a8200c06252a83000872288c5345711c5b7909b81e68a82f8a2b41b493490b74955124a150ab0a8536ab50c25a8542958526d56a213e9551249b5536937c9ac467b34f6e239eed3d84ddcf05834e2b := by decide +kernel
theorem a21 : Q 168 0x50a48365b5506e12d245b50a4996ddc749551449769770f2d52da863aa369d45b5532d2443565443e75359beea8abeb6ea1334164b15a48370f2d2a938532a24906d2695bda89249551458a8995594cb3a9ad770afebeeadefea133417ab15a4a14934955124942aa8628942a156150c7539af096a15532d249b56549be4d6233dfa7b453cf769ec26682dc371590d14724c6492496c925d25264b33b9de2c92ab4d92ea6e1c5945145185175184944926125564c24924925b2556496cd62337dc1daa309a8cd51a27ea315ea89bebab7bfaebb3bdb6f56a3a5aeddc73d9ecf67b519eed67b51d2cf7ebd6974bd707aa8cf7ad6e96a3d547aeb5ba5a8d46a3a5a8dd9751d2d474b92481370412212482082442492444bc2320464105762889381640082a080301894aa0c0021c8a2317d14d62dbc84d3668a8278a2b924a632d11f90421a22f2082bb1449882a21f24924104122887f8924910e7120824510b710020a8242e16252a8300087229a288c57d8b6f21334d150471456001b10210f0a1921a1ef80086fe18863222621898601521e14224377045b8de8bc2a2d1c2a2c9458c43d8515dc4a31bc2e471389c4466fb8dad309e26e2883e281fe22b := by decide +kernel
theorem a22 : Q 176 0x28a28a631591594a3c566d62a50f6b49fd949ddc6749bc5258a2a4ce6315914575d66d6e7383fe63159159159b58a92fb268ae1bb7df7321dac566d62b7aecdac56f5dbef2a9cc6cdacc692bb292798dbd766d76b759d24748fd23748bd22725a43e90ba41e53481d1ff47dd1ef479c966a3be8ebe8dbd770dd1cf471ed6e1bfadd67b5847fa345ddc3741fcfb7b59e2e8df9ae1bbafe717b7af6b373dbd7b59adebd6cb3729b7ae8dba35edeb9b6b759dd670550ae555469c12155610950d8242a159519f0a8555c300a84001c820ab82a15095498002a90040db6132a164023508d3ed5a8d469a0b9456a141b50a0dab0a0db31b41b8ea0da4926952da652492aa289541b8926556532cba6b7447afaedba84cd05ba2b5555555555615519765aab9555855565565555565552b8ab8ab2baab8ceb555578e26b119efd3dda7b099ecd3416deb8ad06d06d249a4aa89250a8558542b355a863aa150a5614b3511874aa89259ab2a29df90d88c36686f467bb436e1f9a0b06fc5600148d289869464399518f025a7694495187c02aa9930c320880e905e634b493850f3c28990ba826438a6fd9645fcc62331fa63b6e6698cd3416631598d1774922de920da4904aa2ce9021a414457d24924904820824924a149048208228e90892a90282000011a8469f691374f2ba099a0b82b := by decide +kernel
theorem a23 : Q 184 0x249249241041205144c7e979c831900b24904b201648a08058205100e905e70488157e021c8a2314d14d14e6e9f84cd058a2b151d7924960b054c5e0b130f4c1d2ff65c4bde0b35960a853c160bac38fd97ceb05369e167e55bca2ca6b119a68d8e7334266e6c24f15a4cfa3000c300288050051054bbc0170131105c30028800144018205071188028276380bb1152af02e965558145774b2b7fec88d9f59b5bef09b7de6b26b22b651cf1040240000200828973c926c44105258924004c42800800516d937026e209b013639144629a29a2dae1784dc2f058a2b151c79249241041205144b7e49225af2482091212c805900b20900b00b0415d01d20bce09102abc043914462fa2a59e28d7ee9f84cd058a2b1525f4916d06d25544928542a14aa8a246150c8da863aa14543109751d48a28c29145b6233dfa7b4b1cf635b9ec26682db62b000c34a261a51a51cca95f812e1a5130a0332e1a5130c34a39a711006030711b118e94525e97638b7ffb622ba631198fd31dadf784cc66b7de0b318acc692bf3cf3cccf99996f94ade5e65e79e71e716fff98714abf997945ff999a54fcc2847f32f38a53f8c38e38e32a52e4b731f12de2dffb7ff89ac466fa357da684cd34d05848e2b := by decide +kernel
theorem a24 : Q 192 0x180020a2082a74e00b80020a05105737f0000a201440284c30418c40288050b392fa502e940ba5105740a2a7dec88d9f59b486133416c84deca8deca41f2492c160b13af50de44c5e582c1606dc1f960b0582c395d96286e0a6dfc14ad79459451546750fd3e73588cdf46efb4d099a0b517dc9f4a3ca6209209a624b1028ae20120100020a2051337920000480100122db4b048816ae041c8a6b16262fa2da63099a0b14562a40e209209a54d44f10288e2082a87e20824820944028820aa1b8820a4b920000480100122db4b048815ee041c8a6b14d62fa2da63099a0b14562a50e942f4934a13a0dccd41f505d40f41b501d3ff495bc4fdd3ef4f9d06d27be937f49eba4f3f94f1d16e277e93b789d7a74e93374930fe545172a288e4f99ca8b4f2bbf9359acd66b37d1b9ed3426682c26715c9254d39f89cbc1538f92260f2c1640deb2c160b0525c4b7f1c7125c14971bffc4ae794525ca95f9ac476bf46dfb6d61334176b15dad27f4e1d37f4ddd36f4d9d35f2da6ae9a7a68e99fa66e997a63e97fb7ffb34bbd2e725ecd18fd9a15e7df92cf1f391dbff25b7fe5a395bedff9ac466fa36bda684cd0584be2b9249241041205144cbe4820912104820514844b2016402c517610bac52101d20bce09102b1c043914462fa2da2a64ee9f84cd058a2b151df := by decide +kernel
theorem a25 : Q 200 0x24924aa8924955214922a245449228a29145e6f79bcf669ecd3dda7b79bdd377e7de6f79bc49008001004144f7e4800014924128805100a140d842ba1450bc01000a2db4b0488165e021c8a2317d14d62da63099a0b14562a48f209a54d4cf10298e2082a87e2092000010408289bfc9008040900200145b69609102c9c043914d144629a2da63099a0b14562a47f24904104814513d792492452fc412242082051096402c80590215d8a296e03a41a9c122058f8087229ac5f45b4552bee613341628ac548dc4133cc40a538820a4b1021750a06c09208001004144f3e4800012120800516da582440b17010e45358a2317d15bdf3184cd058a2b1522f10013498c634a26439953c7025a60d2892a93f80555234a24a4bc30c82ac3a41a998cdd700d4c5371c13850a4be4286c4c857473148fc587ecb4ccc66b31fa63b6e6eb319a682cc62b31a44e0018c604140a00a20a9df802e18014415487105c3002880014461820507106300c6262c1f6274a0514ad7d28145774b2a8fec88d9f59b486133416ca8eec8ad9487c41241354c4105258820ae8512b7020004144020513b79200004801000a2db4b048815fe041c8a68b1317d16d3184cd718a2b15217 := by decide +kernel
theorem a26 : Q 208 0x248669249a4b76924905521124924d24820828124905520a24d24820a041441000008d51346a7dab504da6e382b0820100000a249241082aa2e1051d094290010a200820020020b2ccb41240043982386c7dcb604cd058b938aa3a4953f4906d24824824daa6e909da4924920872820a249099a414543d24820a04144100002d9c435c89c363ee5a684cd05c15a49285394eaa8924a150a85553b512aa285256150c7539aeb550ced579a2d7f93588cf7e9eed3daa5e7b099a0b0a3c56208040000204105249b110290c800828810810020410516d937164dc41363909b1c8a2314d15f62dae1784dc2f058a1438aa93a49a49a492aa24942a156150a4aa4dc2e33c4aa8924daa9b49be4d6233d9a7b7d9eed3d84ddcf05aa3e53924960b05545e2a1e2bb150793198c149721149721960b05d6422eb21c71c49721c49721c4a8794857c557290be6b11dafd1c1edb584cd05dac27fb5a9fe9349a9eea77b7ce93707d26a73a9bf0c30c2e33c24b861850c73f1f585c676f9c970950e94b9ac46eb3fa37fdaeb384cd05a9ae53 := by decide +kernel
theorem a27 : Q 216 0x9249a482415412092482a905126924904905521120924820a041441000008468d46b4fb56a09ccc17056a141b55270ab0e8371264b731d06d2495512492aa28955124b356545b7f3a9a1b11eae03eb6ea13341614f8ad24924105504124905520a24d24820886104905521120920a208000042346a7c3d1ad5a8273305c15a49269249a4904aaafe904b355dd20a2ade924926924820820924905520a24d24904828220a208000046a11a351aad4139982e0ac24bb08049610209249284250e5428a29ee124904a1c329061121950a40920b6cb646b46a7dab52ace826e0782e0ad24aafa483692415484ed21124924924154104924154828a77a49041408251240000235a11a353ed37be826d305c1585552d8542a30542144a00e4154157255be70a85492d84ac21595be70a820e402a12aaab85490300a8295840206d99784cb30b2011ad1a9f6ad4eb46f4c1728ac4100804a02804926658820ae0f8920015244080004122036132ba0010e45118a68afb16de427d3058aaa78a2b := by decide +kernel
theorem a28 : Q 224 0x155555555daa9355565acd2b7eaaaac2ac2aab8c6d5c555615615559daa95561561c5c6725b98eac3892d5c55c713588dd37f4727b5d3735d3709ba6ef3b856e2b904d1c2756dc4048820aad78824800004080924013614000104880d84cae80043914d14462b80e2dbd309f4cd14d14572490410488492492390e365041041221013202641057629bb02c88a222248300081229ac5f45b45569d109a268a68a2b104cf310426362082ba140d81440248200040a06c09000a0024104880d84cae80041914d6288c5f456f7da613219a29a28ac0030c00a20828180428140144c30028400144441028281201226d89c481712058ee249721d111b3eb36a21344d44d47268ab3e209209a12acb88091041636140d8120100020503620b20014000104880d84cce819020645358b1317d16d242649a29a28ae4924904104884920041504104824521104a0a2050526e3620aec52102c803a44a55060010e45118be8b68aac7b81e13703cd14d145724924904104884a5e72026402c92412820a8058209dc10525c4200e9129541800439144629a29a29cdc0f09b81e68a68a2b := by decide +kernel
theorem a29 : Q 232 0x24924e6faaa249558a8955124ac2a25aac5595638bb1375f67b39bba33d84cdcdba2bd8155555604e430c08281572aac392186570541401195572a09561c958463b90b720356904405510140235af55a961741346b81e0b94569be74924d554b61b8f3faa92bce92baeaa49b7cf2a8954df3aa996925556f9dbe7583e384e94aaca6e3a2e3f95d9ad77e8e6f6aecd5d9a682c2d715a8524d42836aa4dbe7583d06d66e43a49c49ac0eaffa0da49a4952da4d4a92577d2573d550c512aa24966aca8b87e4366b0d88c37e8e5f686c26682c2cf1580024120b01cca024961a5110550482c30882a3b40b2c4415c285a514dbf0a28e8552befb45b18239ecb604e1a682cc7938af78e42b950aee716ffc2a39c5bff0950d89d8e40e70cb9579c0642e55df00732820a090006039050040db6132b7e2640b7f129ae589cbecb6bcc2729a682e515a492575d2aaab9f154928676a2552b0a65a1ae929da8a5565369d16efc9ac467b34f6733d84cf669b9b0afc56922da0da41b5544928542a14aa8a246150a2ab50c75428c291433d250a28a29145b6233dfa7b571cf6f2b9ec26682db62b := by decide +kernel
theorem a30 : Q 240 0x923b2492412eca09493205492dc820aec52102c9241208245166702c1021bf0488461d2252a83000872288c5345711c539f21334162acbe28ac2502b8483692492595c2ca8520410492430ca41890b3214812481544520ca4496d96c8d51346a711d1cd04da6e382b493a924920848a24902521057520a3a92852412084153174124964f080a820921da05968248008730470d8e23c39c099a0b172716470940be120da4963f0920b269ac6e169d84104924b17a1908229990b32148124814229065228b6cb174fa1ae44e1b1c478737984cd05c15aaa92a92bb5492daa1b2494caaaaaac2ac2ac2f355e6a928c24c28c28a29124e5f249d5924aac98497498492576233dfa7bb4f669ecd3417f315e6718c105627070c15c264300e7799ca770847320e3889de00a101412f7c0113b05093b42fc140101cec06200d501820b9f010e4d623703cd703dc47703ce6e0784dc0f35c0f342f715c92492410412051524c81192290c9048201621054b5e2100b04414403a4179c12205cb80872288c5345711c539dcc26682c50bbc5587d2492554492ab150c4aa8a255425a4b157158e2ebe6ee9ccf66ba733d9ccd05ba73 := by decide +kernel
theorem a31 : Q 248 0x174f5d1d73fd5737d572f5c9d71f5c5d70f5c1f534f67b39e8cf67b563cf69939ee5639fb9de7b3da1de7b39cacf72b35c4f39bcf66ef9ee5669eeb65db90eeb7fadee7b356ef5b9debf755c241b49259fd0595120486542cc85204924a1482ca85204904920508a4194892db2d91ad1a8d69c474734133417056a86e15b7d06d90daaf96837036ef2d06d2495512492aa28955124caaca65974d7447abaeee9cf5099a0b7456924924814a24955520486948924814a29124902aa52249240a91240356940828468d5a346b47341334170569285241b494292a955b5d2056cf4a28b63a49249a49248151249555205669489248155291291205489285ab4a04146a11a351a8e6826682e0ad24e1e5a4b5fc2955add6af5a9d2d3ea2d2eb47ad0e942b3fa4955124b17aaa1589d44aa8873a48e6755e68bafe4dd19ac4669a3a39ccd099a0b0c1c56924924902a24952520494a44924924a10528a440a91240aa948924900d5a5020a35a35388e8e69677413703c170579554b7950502a8396484b864aa2577950a925bc9584139504e541555552575f05414aacde0112e5410a82958432c100b0d5a5960880cec205008d68d4e23a39a75a34d05ca2b := by decide +kernel
theorem a32 : Q 256 0x924924928524935554a4492492492f8e0a05489240a8a20544920554a449249168ba5020a3544d7aad4b93a09b4dc705692492410914490410882482090412412405480a9051d492f7e3b40b2d0490010e608e7b2d8b8fc099a0b172717b74924924942920d8ed34d7af4819da492492492f4e0a51451240a8a20544a20794a44a449163ba5025eb830d72273d96c5c5de61334170569249249240a8924924902814a249250aaaa52240a0525102aa40a9dbb224035694082846bd46ab52ede826e0782e0ad245b4934955124a150a4aa4dc6d44a150ab0a8612d42aa9db9aea24daa9b49be4d623773fd773cd1d3ed773c26ee782c31f15a4924924902a249249240a8a24924aaa902bcfa40a8944815529128a3a0356955020a11af52f2ead4bb3a099a0b9934916d06d2554492854292aa28bb4a150a30a8515e3d428a8a3a914512da4512588cdf496bc3b6ed2584cd0592f269248f6977f4855245ddd429d752150aa1ee56313a42a3dc50f72b351ed1ec57afd2edf2569767703d3a7ea1ed40cbbf962ebea07175715daf := by decide +kernel
theorem a33 : Q 264 0x49212ec26492c160b058c23930582c161249305761248a48cc466fa33b5c17099a0b19a0c66eeba4924924bfb82944924815144924a14942928415529124920544920554a44924806ad2810508d7a8d6ad4ba7a099a0b82b492552ac1fa40b06e945182f4924924902a24924814a288151248155291249285ab4a04146a11a7dab52e8e826682e0ad24924920d82a24924924a10545102a24924a149420aa948924902aa52249240356940828d6bd56a609d2e7e826e0782e0ad24924955520581f4a449249249420aaa24924902a288151248155291249285ab4a04146b4235eab52efe826682e0ad42926a141b5581741b603d8074938bffa0da5fdd20da557ef512f8e92f4e939beaa8a2554491ceeaca8bdfe4d66b3588cdf4757b4d099a0b0cbc560a0410502482aaabf7aa9094100a0555554085414aafce0100aa085414ac2015402aaa0aa15261052abef82182a840ab0b56965822033b08140235af55a97374eb469a0b9457249248250415049208209108209048a422065c80872082bb145f5c0b242e912954180043914462fa2da2ae5fc84cd058abe78a2b := by decide +kernel
theorem a34 : Q 272 0xb6c73aec365b0dbac2fbac2786d7af58ddbffd9ab2ea9b92c365bbdbabb74b6ab5592d56ab311cb66b899be8f2f6d2dd6682e962b0c938671219cc92c8f824264360311f802400840832483800040800040440501b66733b064321964c170c926b26266fa43b4909920b25917245643637c9649735c92592d92eb2c3792ccee773b6499d931b9dc2a2bb24a28ba892ea3092892492ab26124924984955925b3588cdf7076e0c278305e0d90f0e5c5692641d241b4920a66c7fa4194828c7ba49263bd20920a66c73a418df49241243948448289209041051040000c3f10d86b86b8fb96ca133417056937f4cdd8d7494cd8cf631d8bf4c5ba8c57b14e96cd89f4934d8974c47a4962fe56ce28b9514473fb4e54633986fc9a69ac466b80e3c3da684cd05870e2b4c43a48b68b68364b9ae92e55e744f2c3f96d8779cc44a2516c86a22547512492ea24c2f24966b37d25dae47b87e4b34d0592c561261bc241b4924820c8414619c2482082089617c20992d84920032028144000800a2080000a21b0d70d73d96b21365c7056985749321b5db09e994924ca892e545132a289966281b65dc9ba6bf1faedbab099a0b75e27 := by decide +kernel
theorem a35 : Q 280 0x82082000014482482048410aa338492010020ae0f80a3a004004165a541240043982386c365b026682c5c9c661d06d24d16d24aa892611d42a155be750acdc8750c49a7de9f3a852593d54938a06dcdf4aa89259ab2a799f90d88c36686cd1e9ed0d84cd05874f93000c32130a03248186242c34a31239c34a16186242289212288248c48270b89c4ec4c7511198fdc6d442689a89a8e4d165de492444515d198a33739c3579244632a2fc146719871597f8ec8cc460a339a8a339aa311d9c14673514673545114668b2ee8b2df35446633375659f57757466caf8cdd789ddd719871ef4baf6eb23abdebb567d54751bdc9f75957653dd771f5d467a8cc9633edeb5b3a3f5705cdf7d466e83eb5b31dc96ca3b27fad6c666b93e920d84904d364bd20c93a4925b3492499b8412082892082090490e521121120a20800018be21ae44e7b0d72d9426682e0ad263bd89f45b4c83a70ec6ba5cb10ea28c2ba4963fe545106d42a1e5bff50c8da64de12d06f95144743b4e5463798afc9ac466fa6b358f3f69a1334161cf8ad325e836976836cb23e8369312e9325b5140dba972a28995144cb2ca64c4f65d35bb1337d76dd5bacd05ba2b := by decide +kernel
theorem a36 : Q 288 0x2aa92a924a4c92d92932612496555556f9d5261561255a9aa4a2496d185145224931b24dff24955931b2752556492bb89aefdc1dabb35766dec161db8ac41241312205036040008280840a40001008100200105b6266262009048245345898be8b6921325c6294c566be490984c1630ce2bb186f92582c14970576424c160b057642492492e13ac84924b64aac9559ac476bf47afb546135182d465351b34e904904112ccf849249040908281b48000280200040051040000510d86c89cf65a484c971c1584836120da410242099665c21024924906c20a8420492490540504080010012892000011ad1a8d6bd4defa09b2e382b92426182c91584c160b0984382c5092452498292293a9a6fbadba84f536f6fb3bece2b48249331e10242085519c2092000014490080100410010010596950490010e61b0471f72d81334162e4e32ce20520589080a208208008285240001008100200105b666066200320914d14d62fa2da484c9718b931595f := by decide +kernel
theorem a37 : Q 296 0x2733d241b25cd75116d255268954b71588957b24b68b6434912a3a89252249d4d6e6ffbab7bfab87fa9a682c962b41b49f2d24d16d2692692aa24987f50a85549b7ceb07a8566e43a8624da27687d4297e74b37aa936f9d24d66e43a555e293e8b6aa89259ab2a329f90d88c36686cd1f3ed0db87e682c3df1596dcc749aec365b49ba937436c3bb42ed07b7ced03a4dc8767fd9f767bc36e5396dd5dba5b721f97ab5d993e5b741c466fa3e3dae83b87e682c3d71590d664b24aee37cb25264924bb0924b33b9d92e33ace19db24acd4976515da30928a28928931b26124964aac98d9249c0e49264b937b899bee0edbd9b7b09decd0f3c568369268b6925544928542ab7cea159b90ea1893679d9df50a4b33aa926b3754521d2aa24966aca9e67e436230d9a1b347b7b4361334161df8af9e49649bd92496d90d92c925b679e5a6cb4d9d766127995925126146145125125564c24924924c6c92d92643924b119be92edf984c96ce79a0b258af50deaeebdb0d8cdd9f7ffdf6719baeba0eec7af9eb2faec377b553d47775d671dd771f5d5107d4664b19f6f5addef5705f575d07d6b663f92dc8f35ba3e333466cdfa4906d2ed06d55735124b2ba8542aa8a245450a4896d431d51b4ea2da28a291475899beeb6eacdbea13c1b8db62b := by decide +kernel
theorem a38 : Q 304 0x2da4d761b2d86dd721dd0dc30c30b90f0b56f0c30babb74b71b87570998e5b741c466fbdbb7b61334162038ad245b4934886887ab5128da852e545125da8518da8612d16d148baa245145228b7ff1337dc19b83b70613c19a1ff8ad24eba90aa49acac777496a9aafd5aa748542a8d4fb9aed4ba5da42a8a6a33356ab514673070670968a454d5428a22e0d422b6c56dead47eaeba0ee83eae8cef63374663eb88d82759dd6175dab4eab3a95eeb50ed3fb4eed37baee3eba8cf51992c666b7bf83d5c17d5b6e83eb5b32fc97f3699f5ad8ce9633a5a4d1ba2da693d255ccf5124942aa8a250a85585431d50ad506d551253b565465bf26b119efd3d9acf769ec26682c3f71589d86712090990d8243200249209002102001c0080408000b201420280ccecce5760c8103249ac911b4fd21b7be484c9349697c91590da2fb9b24b9ae492cb32e4bac86c966773b9db24c6e764bb3b854a764945145d45d4614512636492ab26124924caf2497492d9ac466fb83b70613c19b83695c3ef15a49a4f4906d24e53a412ad23a4194828d1fa49268dd20aa41a2f4844924920aa09049241208209449000008d46b4234fb4defa099a0b82b := by decide +kernel
theorem a39 : Q 312 0x9b574935526df3b69e926b36d1d24d24d2692aa249b3f496975524e28955124b35654d9bf21b3436230dbec7ffb436133416d9794e492582c154678c7bb14e2bb19074d1d8d79168f960b0550fe24c525c49cb05829f4f0f3f175909d3f53319c2f0d4f319c1f21725cce79487f725df4f95b273588cdf47f7b4d099a0b10bc4276c7db1749a4dabf68fdbe749b83e93519d3f74cfd82f5b1d6876f9d26ad7aadea1fa4d19f457d10f3f5db0f6c1ce976f9daff6bddaef6b9cd62337d1fbed3426682dadf29a4aa4dbe76b5d2cd449a495514492aa249acf554492cd59519afc86cd0db80e1b1188ed0d84cd0588c5692592ad6385890a28d5f8412496102092490492782820c22432a14812416d96c8d46b4fb56a6a3d04cd05c1584104124b0810492ca85890a409249250e542902902c22432a14812416d96c8d68d46ab5355e826e0782e0ad06d24d4292692aa24942a156150acd56a184b50a8542ac2a18e43a86297ea1554492cd595199fc86c461b343669eed0d84cd05881e2b4906c364a89249544a8895124496d431d51b4ea2d9249289275359beeb6ead53ea13c182db62b := by decide +kernel
theorem a40 : Q 320 0x920daa956edd205b7f4a28daba4924924902a2492492d7e9249260a51440a89240aa948924942d5a5020a3508d3ed5a9bc74133417056924e53a5da693d551249430a85430f2d55144aa8a149585431d50ad5433b55e68d0fe4d6233dfa7bb4f6ddf9ec26682c46715a6edd24d66dbba49c49b6deda7a49a49a4d255449319e92d6eaa49c512aa24966aca8d07e436686c461b7d904f686cd341622f8ad56f9d555555be75526a96d549b2d5533631d5556af55be755261b5615526df3bb8ee13ab53555469d5459d58558596aa55c273a9d56f9ea670faa6abb84ee43ab0d4ce0f56133ffa6bb11aefd207ed5d9abb34d0588ae2b49b5ae936b1da476f9d26e0fa4d98f63fd8bf60fd6d75a9dbe749b40eadbaafea67a4dbaf6e9d11f3f7cfaf3d1db9f6e5db8f6e1ccf7223cd62337d205ed34d34162278ac16dfc33966e13b6ee1909665b0b36d9db470c84dacf000042040316e082b4f809b01081000080880a036cb3caec00337c73d337a623e9bec80fb7a613e99bd3344471590d664b24b24b25b25d64364b2c1bad9ee13b24acd5772556b349a98ec924321a22f7321bb7384864324925c8726124924925f4f24b77b119be900f6dec277b36f66887e2b904d2a6db7881b67102893124000010518af08289bfc900800810810020410416da58b4b1033bc720cdf1c8a68a2315f62da63099a0b1443715b5f := by decide +kernel
theorem a41 : R 328 2 0x41b41b4a150a54b6a24942a15615098e36a14ea8542955144aa86225e96ad4ed579a31f2e88dd359efd7482f3d84cd05ba2b41b41b49acf4992da8a06d250bd42a150b2ab50b2de7a0da5ca8a06d32a28996594c9a3ecba2374d66faedbab099a0b75e27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (A (A (A (s a0) (s a1)) (A (s a2) (A (s a3) (s a4)))) (A (A (s a5) (s a6)) (A (s a7) (A (s a8) (s a9))))) (A (A (A (s a10) (s a11)) (A (s a12) (A (s a13) (s a14)))) (A (A (s a15) (A (s a16) (s a17))) (A (s a18) (A (s a19) (s a20)))))) (A (A (A (A (s a21) (s a22)) (A (s a23) (A (s a24) (s a25)))) (A (A (s a26) (s a27)) (A (s a28) (A (s a29) (s a30))))) (A (A (A (s a31) (s a32)) (A (s a33) (A (s a34) (s a35)))) (A (A (s a36) (A (s a37) (s a38))) (A (s a39) (A (s a40) (s a41)))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk B p11u2d1 p11u2d2 330 10
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem a0 : Q 0 0xd490fa91fe123beb0ece12591bc965b81919cb7eb81c0e070322fc0c8ae5b81ab5f5ad913c88fafae07036deadb56bd2c7cf03258e1f513fe0cd62337d21f90dc2bf433426682c08e2b57390bd4ee4278daae371b8dae7e3641f20b903c80e3ff6a7ac1d46c0751d2d80feb1fbb01d4eea7753ba9dd463ef53bd6d463e751d6d73ea351a8d46a3133a8d5ae6b119be855ed6d7f0db5e0b6d79a02f1592c7beb0fd5ac3c7ae4b54b8f3d52e3c7d5aa5d70fab1df8edc75ea57d5a8c74f6b1cfeaed639755bfafe64b1c7fcd464b1c3a8e97f31bfa8d474b51d6e96a3137a8d46267518ddcd62337d0a7daccfe19a0b667809d99e6c236f861846cf0f2e185b71bd5770381c0c6bebbf5c0e06a381a95d770d6e1adc30b6e13deaa31abc35b51c2a3add2d46a33588cdf587f6b0fc69ec3f099a0b6878ac68e33f19b8cbc64eab18f8c5c61e30717f8bdc5de2e716f8b5c59e2c7633a8c57e2b71578a9d474b14ffac52eb671478a1d4627f51d2c4ef5b51a8d4626f51a8c4cea3ada8d5aead73588cdf427f69a13341601729897c4afb3127decb77b2ddef965b66392c48e4b2d88fc46ebb75dbaedc45e5bf5a8c44ea572ddef0783ade0fd621fc192f06a356ba8eb6a351a8d46a356bab5cd62337d09bdad0f09b43cd3416d0f15885c41e207b43fea5f0fbf6c3de1e70ef875c39e1c70df9a1b7b435e730d3b81c33e1970c7861c2fe1770b79ac3fb587ecd70b3dac3f39b75ed0afd0c2aec3f0a7b0fdbae6b0fc28e13f09bb75c25e1273423e1177df9a10f08383fc1ee0efa5839c1be0d7c9833c560c705f82dcd057829c13efb704b823c10e2b03fe4c0ee06f0339a05f753815c09eccf29811c5603f35d4e037017b43d99e0276878ad99e6b43c03e01729b43c56ccf007801cd := by decide +kernel
theorem a1 : Q 8 0x1bfd88f09bdcdde6e736f9b5cd9eb573639afcd6e6af819a9e064cf81b4de07eb34f9a5cd1e68781fae070381c0d80e67f60b979e070381945c97e7b81b01d80e3a7818afc44e6b119a69afb0cbda684cd05823c56677337999ccbe65725993cc8e63f31b98bed74b313987cc2e60f30397fcbeea5755b97bcbceab7f5af9cb1eab727f92ded6457b5925cbbe5d71fba95ed639f52bdac72ea57ad8adc55ea57b5d2cb9e5c73588cdf431f69a1334160871596fcb6e1b623c2b472da4d761b2dc2ea4dd0daeeb61bf5c0d5ae1bf5b01d82e1bf5c0e070349b01e06ab7f5af9cb70327baedd2db01e07ab5d8a9cb66b11ba7cd74fafdc30f6ba7c26682c0ff9384b5f0c30c30f2e12d3ac3e37a96e070381c0e0659f81965d4ef032c796e1add6c970eb0353bc3f384963ef86b7ad2e06ad714bdecd62337d61fdac3f3587e69a0b02f8ae12c3c257f87970c257786125c6f52dc0cade5bf5c0e07032da9de06ab781a9dcacf0d6c974b86b70d6eb6a7787581a9de125c2b67c19ac466fac3f2afb0fd9aec3f099a0b7538acaae54f6dbabc774a8f1b19d2dd29f8cdd29b94bca4e51f6a7a9dca2e335eb943ca0e4ff27b92d4eea77adaf5c66db53ba9dc663ef53bd6c71edb147887c674b2593bcd62337d0b3da684cd349ce4df02b8ae126bc2b4787970c30c2db8deabb81fad764cf81931e070381a9dc97e4b75dc35b86b6dba5ebeb86153bd6d7aedbd54ef0fce1143e0cd62337d61f9ac3f39b0fc26682c09e2b2592bf577574677b19ba33a5ba4a73d9ecf67b24f9eed6ecac92e7bf5eba8cdb6db56bd2d47aa8cf633a5eb5b5192c674b25b05cd62337d6ebdaccf099a0b66794d99e48f := by decide +kernel
theorem a2 : Q 16 0x12d53edb7496bd7d5ac1dbee91719ba8473dfb3ff571b3638cd73ea9f4af993dd58792ca8edb19d2db75b1992e371b19ae7e375b54bb6c63e4b198bbc969575ff88cdf43df6affc26682d7fe94f0738ad27eb499bde3694749f2e3693f49f2d26e92f493b31d26938da47d4ce93583b7dd22e907447a0fcf6ea6749ac1cd7e64749c6e371b8ddec8df1b8d8f3e363171239a69ae266fa1e7b4d099ae306f8af5487eaeeae8cd20eea21d0fe8373d79d7d7671f35b98fcc6ee8ce968ff47beba8cf51992c674bd6b6417d552e3c7d466b87d6b630f258cc5de8ef60b9ac466fa1dfb4d099a0b06be4d1ce8df46ba33c36b475dd6c3647760fa31d5ae8bf0df2d16e8af0db31cb68a744faec365b44b86dd447ba88743fa0bcf4e75776f9c5cd5e62f0d96cb6eaedd2d903d83fab5d8c1c5fe5b359acd71337d0ebda684cd05833c56877437a19e181d6d0be857427c284741fa0dd05f033c39dfe0703387c0cc0f0381c0ca6f032639ee07032cfc0eb6c2f5eba09d03e7b24ba05d01e407818ede062d711f9ac466fa1b7b500e7ff3426682c15e2b3fbb11e13f79f9cfbe7d73e7c27c784f7e7b73d79e9e0679f81facf2ec1781933cf1f4b81fae067873bfc0ce9f03383c0cbfe5f781c0e0652f293c0cf7031ffc0c75f0316788dcd62334d3558e1af399a1334160a715a99d4ce7778564e76f86075b5339d9d9fea673af9d5e07033a7c0fd6be76a7c0d4af0381c0e0659f819d1ca3f033dc0da9f0352bc0d4af4b6a79cfd4ae39781ab5c58ebb73588dc0fe869ed70384dc0e69a0b04f8ad5ce7373979c9e36ab8dac1e36b9f583b11ce3e7173879c1da9eb0760399fd82e5ef603a9dd4eea7753ba9dd7aea77ad927c8bea351a8e96a3ada8d46a351a8e96a356b9ac466fa19fb5b5e136d79adaf3412e2b := by decide +kernel
theorem a3 : R 24 5 0x49fad3cf0aee169b96c9693d4b68773f3a99cb6ae737799dcb70d6d76a4f86b65bf592d73fbb6fbeb4b2da91e184aaf092f5573c24b8468fb35f388cdf57ce6b10bdabe7099a0b0878ad47ea37499fbd4cea2f513a87d27cb50ba83d266f7503a7fd3ee9ef49ad1d27eb4f3a77d30ea6749aa7d2690f453a27d0de7df3eba99d27eb39b9b9ccde932d7961ca9e4d7257921c85ea671ef8dbc67e24f34d3588cd7d883ed3426682c20e2b853bebbe5f2e15db6e37aaed0ce7cf86b69d74e7a71d37e7775939cbcdbe6675dc30b6e1d7587970d6db74b53ba6df5a5eabff53bc2b0f8466f7b359acdf440f6a6bd34e684cd0583fc570a67c367ef86b61be5a65d31e1be5bb4b0d91dd769875df2f965b4bf86dd48fba1b8618613939b5ccbe1b8612bbbb0bb0909e1d5c232f2d9acd66b119be87fd4be684cd0583dc570b4dd4cf096d2ffcbe5f2c96bd7533ea5b44ba13cf8eb273b7f2e1ada99d2efcb4b7c6cd9e6572dc30c3cb86b7cb777af1e1d7671b8561e3d78496b9f8da59f55c3ded5ae327bdf6cd66fa1f7b7b6ebed9a682c1de2b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (A (A (s a0) (s a1)) (A (s a2) (s a3)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk B p11u2d0 p11u2d1 29 8
abbrev Q i w := R i 8 w = true
theorem s {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem a0 : R 0 1 0xe71be35c678c7b0e2fc5b8af14e27c4b88fc5e21c3f8770de19c2f85709e11c1f837c6e0bc1381f02e6b119be80fb4d099a0b00e2b = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (s a0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [15, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩
theorem lower14 (s : ℕ) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply ExactFront.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply ExactFront.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩

end PEqualNP.Outside.V_meta_127856__k14

theorem PEqualNP.Outside.V_meta_127856__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127856__k14.upper14, PEqualNP.Outside.V_meta_127856__k14.lower14⟩
