# Q484 Lean工程

证明库入口为Q484.lean，导入Q484目录内除Checker以外的所有模块。Checker独立提供公理审计、参数审读和批次合并检查。源码仍在研究中，构建结果以对应源码哈希的云端日志为准。

## 固定环境

Lean 4.36.0，提交611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9。Mathlib提交fc4f59e577feb1a4956671bc04ac18aaaf8cd842。Python 3.10以上。只在指定Google Cloud VPS执行编译和验算。使用该机/mnt/q248/lean-4.36.0-linux、/mnt/q248/mathlib.commit及/mnt/q248/codespace/.lake/packages下已构建的依赖。依赖缓存由项目环境提供，清洁重建覆盖所有Q484模块。

## 冻结及重建

在含Q484Lean和formal的父目录运行以下命令。第一条只刷新根入口，第二条重新生成入口并打包。冻结前停止源码改动。

```text
python formal/audit/package.py --root-only
python formal/audit/package.py
```

第二条输出formal/audit下的源代码tar文件及SHA256。归档包括源码、根入口、工具链声明、构建脚本、外部文献对照和sources.json。将归档同步至指定Google Cloud VPS，核对SHA256，解压到一个新的空目录。进入解压目录，仅由负责人在该VPS执行

```text
python3 formal/audit/clean.py --jobs 4
```

启动时打印新的/mnt/q248/q484-clean-*目录。脚本检查源码哈希、工具链、Mathlib的Git提交及已跟踪文件状态。它在新目录中重新生成所有审计批次，不读取增量目录中的Q484产物，不修改原队列。每个任务使用两个Lean线程，超时600秒。按机器余量选择1至16个并发任务。

## 读取结果

新目录的formal/logs含版本及二进制哈希、source.txt、status.txt、各模块日志、Root.log、Checker/AuditAll.log及generate.py.txt。仅完整构建和审读脚本通过后写入result.json。额外逻辑公理、占位证明及未经分类的不安全声明均导致失败。构造子编号实现的单列条件见formal/audit/README.md。

theorems.jsonl逐行列出模块、内核定理名和Lean展示的类型。review.py.txt另列两个选定接口的命题输入和结构字段。对照formal/External.md逐项核对外部假设、引用条件及主定理的实际应用。result.json将人工审读状态单列。编译和公理审计使用同一Lean工具链，独立内核回放须另外进行。
